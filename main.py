import os
import sys
from math import gcd, isqrt


def _sieve(limit):
    s = bytearray(b"\x01") * (limit + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if s[i]:
            s[i * i :: i] = b"\x00" * len(s[i * i :: i])
    return [i for i, v in enumerate(s) if v]


SMALL = _sieve(1000)
# Deterministic Miller-Rabin bases for n < 2**64.
BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
GROUP_BITS = 320
BATCH_M = 64
_PRIMORIAL = 1
for _p in SMALL:
    _PRIMORIAL *= _p


def is_prime(n):
    if n < 2:
        return False
    for p in SMALL:
        if p * p > n:
            return True
        if n % p == 0:
            return n == p
    d = n - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in BASES:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _is_prime_large(n):
    """Miller-Rabin for n already known to have no prime factor <= 1000."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = n - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in BASES:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho_single(n, c_start=1):
    """Brent Pollard-rho for one composite n; returns a proper factor."""
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    for c in range(c_start, c_start + 64):
        y = 2
        r = 1
        q = 1
        g = 1
        m = 128
        while g == 1:
            x = y
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = gcd(q, n)
                k += m
            r *= 2
            if r > 1 << 23:
                break
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(abs(x - ys), n)
        if 1 < g < n:
            return g
    return n


def batch_factors(ns):
    """One proper factor for each composite in ns, via batched Brent rho.

    A single rho sequence runs modulo the product of a group of numbers, so
    one Python loop serves the whole group: a collision modulo any prime
    factor shows up in gcd(product of differences, group product).  Groups
    are capped by total bits so the big-int multiplications stay cheap.
    """
    result = {}
    pending = list(ns)
    while pending:
        group = []
        bits = 0
        for n in pending:
            if group and bits + n.bit_length() > GROUP_BITS:
                break
            group.append(n)
            bits += n.bit_length()
        pending = pending[len(group):]
        _batch_group(group, result)
    return result


def _batch_group(group, result):
    c = 1
    N = 1
    for n in group:
        N *= n
    y = 2 % N
    r = 1
    q = 1
    m = BATCH_M
    while group:
        x = y
        k = 0
        while k < r and group:
            ys = y
            batch = min(m, r - k)
            for _ in range(batch):
                y = (y * y + c) % N
                q = q * (x - y) % N
            g = gcd(q, N)
            if g > 1:
                extracted = []
                for n in group:
                    gn = gcd(g, n)
                    if 1 < gn < n:
                        extracted.append((n, gn))
                    elif gn == n:
                        # Both factors collided inside this batch; replay it
                        # step by step against n alone to split them.
                        yy = ys
                        fac = None
                        for _ in range(batch):
                            yy = (yy * yy + c) % N
                            gg = gcd(x - yy, n)
                            if 1 < gg < n:
                                fac = gg
                                break
                        extracted.append((n, fac if fac else rho_single(n, c + 1)))
                for n, fac in extracted:
                    result[n] = fac
                    group.remove(n)
                if not group:
                    return
                # Project the running sequence onto the remaining numbers;
                # modulo each remaining prime it is unchanged, so the Brent
                # anchor and block size stay valid.
                N = 1
                for n in group:
                    N *= n
                y %= N
                x %= N
                q = 1
            k += batch
        r *= 2
        if r > 1 << 23:
            for n in group:
                result[n] = rho_single(n, c + 1)
            return


def factor_all(xs):
    """Prime factorisation (sorted list) for each x in xs."""
    outs = [[] for _ in xs]
    # Work items: (index, remaining composite-or-prime part).
    work = []
    for i, x in enumerate(xs):
        n = x
        # One C-level gcd against the primorial replaces 168 Python trial
        # divisions when x has no prime factor <= 1000 (the common hard case).
        if gcd(n, _PRIMORIAL % n) > 1:
            for p in SMALL:
                if p * p > n:
                    break
                while n % p == 0:
                    outs[i].append(p)
                    n //= p
        if n > 1:
            work.append((i, n))
    while work:
        composites = {}
        nxt = []
        for i, n in work:
            if n == 1:
                continue
            if _is_prime_large(n):
                outs[i].append(n)
                continue
            s = isqrt(n)
            if s * s == n:
                nxt.append((i, s))
                nxt.append((i, s))
                continue
            composites.setdefault(n, []).append(i)
        if not composites:
            work = nxt
            continue
        facs = batch_factors(list(composites))
        for n, idxs in composites.items():
            d = facs[n]
            for i in idxs:
                nxt.append((i, d))
                nxt.append((i, n // d))
        work = nxt
    for out in outs:
        out.sort()
    return outs


def solve(data):
    nums = list(map(int, data.split()))
    if not nums:
        return ""
    n = nums[0]
    xs = nums[1:1 + n]
    cache = {}
    uniq = []
    for x in xs:
        if x not in cache:
            cache[x] = None
            uniq.append(x)
    for x, fac in zip(uniq, factor_all(uniq)):
        cache[x] = " ".join(map(str, fac))
    return "\n".join(cache[x] for x in xs) + "\n"


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    try:
        names = [f for f in os.listdir(in_dir) if f.endswith(".in")]
    except OSError:
        names = []
    if names:
        os.makedirs(out_dir, exist_ok=True)
        for name in names:
            with open(os.path.join(in_dir, name), "rb") as f:
                data = f.read()
            with open(os.path.join(out_dir, name[:-3] + ".out"), "w") as f:
                f.write(solve(data))
    else:
        sys.stdout.write(solve(sys.stdin.buffer.read()))


if __name__ == "__main__":
    main()
