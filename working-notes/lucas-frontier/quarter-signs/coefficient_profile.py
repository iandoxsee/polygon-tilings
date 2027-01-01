"""Direct sign-test rows by number of odd square-class primes.
No sampling or density-one results are credited as eventual coverage.
"""
from collections import Counter
from math import gcd

from check_transfer import odd_sf, primes
from scaling_census import B, row


def profile():
    counts = {'positive': Counter(), 'negative': Counter()}
    for p in range(2, B+1, 2):
        for r in range(1, B+1, 2):
            if gcd(p, r) > 1:
                continue
            if p*p > 4*r and (p % 4 == 0 or r % 4 == 3):
                tag, d = row(p, r)
                assert tag == 'prior' or (tag == 'positive' and d == odd_sf(r))
                counts['positive'][len(primes(odd_sf(r)))] += 2
            if p % 4 == 2:
                d = odd_sf(r*((p//2)**2 + r))
                tag, test = row(p, -r)
                if r % 4 == 3:
                    assert tag == 'negative' and test == d
                else:
                    assert tag in ('prior', 'no')
                counts['negative'][len(primes(d))] += 2
    for key, hist in counts.items():
        print(key, sum(hist.values()), sorted(hist.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    profile()
