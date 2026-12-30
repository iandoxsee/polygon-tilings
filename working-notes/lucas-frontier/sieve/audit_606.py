"""Replay the five exceptional supports and the first-quartet checks through 606."""
from math import prod
from sys import argv
from count_bases import covered, support


# N, active prime, order of tau, second multiplier, split-prime flag.
ROWS = {
    505: (101, 5, 16, 0),
    511: (73, 3, 74, 0),
    545: (109, 3, 16, 0),
    547: (547, 7, 46, 0),
    589: (31, 3, 20, 0),
}


def run(n, method):
    if n in ROWS:
        if method == 1:
            from twelve import audit
        else:
            from audit_twelve import audit
        audit(n, *ROWS[n])
        return
    prime = support(n) == [n]
    if method == 1:
        if prime:
            from rational_halves import check
        else:
            from composite_halves import check
    else:
        if prime:
            from audit_rational_halves import audit as check
        else:
            from audit_composite_halves import audit as check
    result = check(n)
    assert result == "1 1 1 1 1 1 1 1 1", (n, result)
    print(n, "first quartet", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Leave assertions enabled")
    new = [n for n in range(501, 605) if n % 2 and n == prod(support(n))]
    assert len(new) == 41 and set(ROWS) <= set(new)
    assert sum(support(n) == [n] for n in new) == 15
    for n in range(31,607):
        assert covered(n) or prod(x for x in support(n) if x != 2) in new
    selected = list(map(int, argv[1:])) or new
    assert set(selected) <= set(new)
    for n in selected:
        for method in (1, 2):
            print("N", n, "implementation", method, flush=True)
            run(n, method)
    print("Verified", len(selected), "supports")
