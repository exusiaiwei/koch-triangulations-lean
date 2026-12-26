"""Independent integer reproduction of the Lean certificate.

Run with Python 3.9+. The proof of the recurrence and its monotonicity
under coarsening is separate. All arrays start at index 0.
"""


def convolve(a, b):
    """Polynomial product by Kronecker substitution in base 256**width."""
    # Each coefficient is at most B, strictly less than the lane radix.
    B = min(len(a), len(b)) * max(a) * max(b)
    width = max(1, (B.bit_length() + 7) // 8)

    def pack(v):
        return int.from_bytes(b''.join(x.to_bytes(width, 'little') for x in v), 'little')

    x = pack(a)
    y = x if b is a else pack(b)
    size = (len(a) + len(b) - 1) * width
    buf = (x * y).to_bytes(size, 'little')
    return [int.from_bytes(buf[k:k+width], 'little') for k in range(0, size, width)]


def fusion(a, d):
    """Twice the convex product, interpolated onto grid 0, d, 2d, ..."""
    n = len(a)
    ends = convolve(a, a)
    corr = convolve(a, a[::-1])[n-1:]
    starts = [corr[0]] + [2*x for x in corr[1:]] + [0]*(n-1)
    cover = 0
    out = []
    for left, right in zip(starts, ends):
        cover += left
        out.append(2*d*cover - (d-1)*(left+right))
        cover -= right
    return out


def coarsen(a):
    """Twice the result of splitting odd-index masses between neighbours."""
    v = [0] + a + [0, 0]
    return [v[k-1] + 2*v[k] + v[k+1] for k in range(1, len(a)+2, 2)]


def truncate(a, exponent, bits, minimum=0):
    """Round down all entries in the same units, then trim trailing zeros."""
    shift = max(minimum, max(a).bit_length() - bits)
    b = [v >> shift for v in a]
    while b[-1] == 0:
        b.pop()
    return b, exponent + shift


def witness(depth, fine=17, precision=54, trace=None):
    # At level s, u[j] * 2**eu and l[j] * 2**el sit at index j*d.
    u = l = [1, 1]
    eu = el = 0
    d = 1
    for s in range(1, depth+1):
        u, l = fusion(l, d), convolve(u, u)
        eu, el = 2*el - 1, 2*eu
        if s > fine:
            u, l = coarsen(u), coarsen(l)
            eu, el = eu - 1, el - 1
            d *= 2
        bits = max(12, precision - s)
        prev_u, prev_l = eu, el
        u, eu = truncate(u, eu, bits, 1)
        l, el = truncate(l, el, bits)
        if trace is not None:
            trace.append((s-1, eu-prev_u, el-prev_l, len(u), len(l)))
    return sum(u)*sum(l), eu + el


def beats(depth, m, e, num, den):
    """Certify m*2**e > (num/den)**(2**depth) via outward rounding."""
    p = 192
    a, f = ((num << p) + den - 1) // den, -p
    for _ in range(depth):
        a *= a
        shift = max(0, a.bit_length() - p)
        a = (a + (1 << shift) - 1) >> shift
        f = 2*f + shift
    if m.bit_length()+e != a.bit_length()+f:
        return m.bit_length()+e > a.bit_length()+f
    return m << max(0, e-f) > a << max(0, f-e)


def test():
    # Compare against directly expanding all fusion intervals.
    a = [1, 0, 9, 2]
    for d in (1, 2, 3, 8):
        direct = [0]*(2*len(a)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(a):
                for r in range(abs(i-j)*d, (i+j)*d+1):
                    k, rem = divmod(r, d)
                    direct[k] += 2*x*y*(d-rem)
                    if rem:
                        direct[k+1] += 2*x*y*rem
        if direct != [d*t for t in fusion(a, d)]:
            raise ArithmeticError('fusion')
    if coarsen([1, 2, 3, 4]) != [4, 12, 4] or coarsen([1, 2, 3]) != [4, 8]:
        raise ArithmeticError('coarsening')
    if witness(1) != (24, 0) or beats(1, 81, 0, 9, 1) or not beats(1, 82, 0, 9, 1):
        raise ArithmeticError('power comparison')


if __name__ == '__main__':
    test()
    import re
    from pathlib import Path
    trace = []
    m, e = witness(46, fine=17, precision=54, trace=trace)
    plan = Path(__file__).resolve().parents[1] / "Koch" / "Replay.lean"
    rows = re.findall(r"^  \| (\d+) => ⟨(\d+), (\d+), (\d+), (\d+)⟩$", plan.read_text(), re.M)
    if trace != [tuple(map(int, row)) for row in rows]:
        raise ArithmeticError("schedule differs from Replay.lean")
    if (m, e) != (50860359, 223996676172541):
        raise ArithmeticError("wrong witness")
    if not beats(46, m, e, 90830965892, 10**10):
        raise ArithmeticError("could not certify threshold")
    if beats(46, m, e, 908309658921, 10**11):
        raise ArithmeticError("unexpected extra precision")
    print(f"PASS  All {len(trace)} rounds, terminal witness {m} * 2^{e}, C_111 > 9.0830965892")
