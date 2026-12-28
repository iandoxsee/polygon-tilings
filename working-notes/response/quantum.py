"""Check the local quantum constraints and Fisher identity over the rationals."""
from fractions import Fraction as F

assert __debug__


def tilings(k, l):
    cells = k * l
    def visit(free, h, v):
        if not free:
            yield (h, v)
            return
        a = free & -free
        i = a.bit_length() - 1
        if i % l < l - 1 and free & (a << 1):
            yield from visit(free ^ a ^ (a << 1), h | a, v)
        if free & (a << l):
            yield from visit(free ^ a ^ (a << l), h, v | a)
    return set(visit((1 << cells) - 1, 0, 0))


def verify(k, l):
    x = F(3, 2)
    states = tilings(k, l)
    # At even length V is even. Factor out the common parity in general.
    parity = next(iter(states))[1].bit_count() % 2
    amp = {s: x ** ((s[1].bit_count() - parity) // 2) for s in states}
    hist = {}
    pairs = 0
    for h, v in states:
        count = v.bit_count()
        assert count % 2 == parity
        hist[count] = hist.get(count, 0) + 1
        both = h & (h >> l)
        while both:
            a = both & -both
            both ^= a
            other = (h ^ a ^ (a << l), v | a | (a << 1))
            assert amp[other] == x * amp[h, v]
            pairs += 1
    z = sum(a * a for a in amp.values())
    # State derivative before normalization, up to a common scalar term.
    d = {s: F(s[1].bit_count(), 2) * a for s, a in amp.items()}
    inner = sum(a * d[s] for s, a in amp.items())
    qfi = 4 * (sum(t * t for t in d.values()) / z - (inner / z) ** 2)
    weights = {v: c * x ** v for v, c in hist.items()}
    norm = sum(weights.values())
    assert norm == z * x ** parity
    mean = sum(v * w for v, w in weights.items()) / norm
    info = sum((v - mean) ** 2 * w for v, w in weights.items()) / norm
    assert qfi == info
    print(k, l, len(states), pairs, f"{float(info):.8f}")


if __name__ == "__main__":
    print("height length tilings flip_pairs Fisher_information_at_x=3/2")
    for size in [(2, 2), (2, 5), (3, 6), (4, 5), (5, 6), (6, 6), (6, 7)]:
        verify(*size)
