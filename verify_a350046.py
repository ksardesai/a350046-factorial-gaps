"""Finite checks for OEIS A350046. Run with Python 3.8 or later.

Only the standard library is needed. The argument for x >= 4,000,000,
where x = sqrt(m/2), is analytic and is given in the accompanying note.
"""

from bisect import bisect_right
from math import isqrt

LOWER_X = 3_000
UPPER_X = 4_000_000
FIRST_FORCED = 1_799


def sieve(limit):
    prime = bytearray(b"\x01") * (limit + 1)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes(1 + (limit - p*p) // p)
    return prime


def exponent(m, p):
    """Legendre's formula for the exponent of p in m!."""
    total = 0
    while m >= p:
        m //= p
        total += m
    return total


def check_small(primes, prime):
    survivors = []
    for m in range(2, FIRST_FORCED):
        exps = [exponent(m, p) for p in primes[:bisect_right(primes, m)]]
        gaps = [a - b for a, b in zip(exps, exps[1:])]
        if all(d <= 1 or prime[d] for d in gaps):
            survivors.append(m)
        if m == FIRST_FORCED - 1 and any(d > 0 and d % 4 == 0 for d in gaps):
            raise ArithmeticError("The proposed sharp threshold failed")
    print("Qualifying m through 1798:", *survivors, sep=" ")
    print("1798 has no positive gap divisible by 4.")


def check_intervals(primes):
    # Find one pair with the required drop. Searching only up to 2*sqrt(m)
    # is a speed optimization. Failure to find a pair aborts verification.
    m = FIRST_FORCED
    end = 2 * LOWER_X**2
    count = 0
    while m < end:
        j = bisect_right(primes, isqrt(4*m))
        for i in range(j - 2, -1, -1):
            p, q = primes[i], primes[i+1]
            d = exponent(m, p) - exponent(m, q)
            if d > 0 and d % 4 == 0:
                # Neither exponent changes before the next multiple of p or q.
                m += min(p - m % p, q - m % q)
                count += 1
                break
        else:
            raise ArithmeticError(f"No witness found at m = {m}")
    print(f"Covered 1799 through {end-1:,} in {count:,} intervals.")


def check_prime_blocks(primes):
    # For a <= sqrt(m/2) < the prime after a, b is the fourth prime after a.
    first = bisect_right(primes, LOWER_X) - 1
    stop = bisect_right(primes, UPPER_X - 1)
    if primes[first] != 2999 or primes[-1] < UPPER_X or stop + 3 >= len(primes):
        raise ArithmeticError("Check sieve endpoints")
    for i in range(first, stop):
        a, b = primes[i], primes[i+4]
        if (b - a)**2 >= a:
            raise ArithmeticError(f"Block failed at a = {a}, b = {b}")
    print(f"Verified (b-a)^2 < a for {stop-first:,} prime blocks.")


if __name__ == "__main__":
    flags = sieve(UPPER_X + 1000)
    primes = [p for p, flag in enumerate(flags) if flag]
    check_small(primes, flags)
    check_intervals(primes)
    check_prime_blocks(primes)
