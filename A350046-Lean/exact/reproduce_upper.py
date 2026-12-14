"""Rebuild and check the packed four-prime witnesses in Upper.lean.

Run with Python 3.8+ from the directory containing both files. This script only
reads Upper.lean. Lean checks every mathematical property independently.
"""

from math import gcd, isqrt
from pathlib import Path
import re


def likely_prime(n):
    """Fast search filter. The later gcd test certifies all accepted primes."""
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        if n % p == 0:
            return False
    d = n - 1
    r = (d & -d).bit_length() - 1
    d >>= r
    for base in (2, 3, 5, 7):
        b = pow(base, d, n)
        if b in (1, n - 1):
            continue
        for _ in range(r - 1):
            b = b * b % n
            if b == n - 1:
                break
        else:
            return False
    return True


def previous(bound):
    candidate = bound if bound % 2 else bound - 1
    while not likely_prime(candidate):
        candidate -= 2
    return candidate


def next_witness(a, multiple):
    s = previous(a + isqrt(a - 1))
    r = previous(s - 1)
    q = previous(r - 1)
    p = previous(q - 1)
    if not (3_000 <= a < p < q < r < s <= 1_000_100_000 and (s - a)**2 < a):
        raise ValueError(f"Invalid interval at {a}")
    if gcd(p * q * r * s, multiple) != 1:
        raise ValueError(f"Composite candidate at {a}")
    if p - a >= 32768 or max(q - p, r - q, s - r) >= 512:
        raise ValueError(f"Witness too large at {a}")
    word = (p - a) + ((q - p) << 15) + ((r - q) << 24) + ((s - r) << 33)
    return p, word


def main():
    source = Path(__file__).with_name("Upper.lean").read_text(encoding="utf-8")
    literal = re.search(r"def multiple : Nat := (0x[0-9a-f]+)", source)
    multiple = 1
    for i in range(2, 31_626):
        multiple *= i // gcd(multiple, i)
    if literal is None or int(literal[1], 16) != multiple:
        raise ValueError("Incorrect least common multiple")
    pattern = (r"private theorem t\d+ : Interval (\d+) (\d+) :=\s+"
               r"checked (\d+) (0x[0-9a-f]+)")
    count = 0
    a = 4_000_000
    for left, right, size, expected in re.findall(pattern, source):
        if a != int(left):
            raise ValueError(f"Missing coverage after {a}")
        packed = 0
        for j in range(int(size)):
            a, word = next_witness(a, multiple)
            packed += word << (42 * j)
        count += int(size)
        if packed != int(expected, 16) or a != int(right):
            raise ValueError(f"Batch starting at {left} failed to match")
    if a < 1_000_000_000:
        raise ValueError("Insufficient coverage")
    print(f"Verified {count:,} four-prime blocks from 4,000,000 to {a:,}.")


if __name__ == "__main__":
    main()
