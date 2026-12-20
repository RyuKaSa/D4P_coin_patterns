# Coin patterns: the problem

_The text below was written by Claude Opus 5.5 and is copied without change from the original attempt._

## The problem

The greedy method gives change with the largest possible coin first. A coin system is *orderly* if this method always uses the smallest number of coins.
Add the coins one after the other. After each coin, write + if the system is orderly, and - if it is not.

C. A. Van Cott and Q. Zhang ([arXiv 2303.00078](https://arxiv.org/abs/2303.00078), Conjecture 5.2) studied the pattern + + + - - ... - +.
- Part 1: no system with 3r + 1 coins (r ≥ 2) has this pattern.
- Part 2: with 9 coins, only the families E and F have it.
- Part 3: with 3r + 2 coins, only the families D and G have it.

## The theorem

For each r ≥ 4:
- a system with 3r + 1 coins and the pattern exists. Example, 13 coins: 1, 2, 4, 5, 7, 8, 11, 12, 15, 18, 22, 25, 32.
- a system with 3r + 2 coins and the pattern exists that is not in D and not in G. Example, 14 coins: 1, 2, 4, 5, 7, 9, 12, 15, 17, 20, 25, 28, 33, 41.

Thus parts 1 and 3 are false.

## Why it is useful

- The greedy method is fast but not always correct. The pattern shows that you cannot test a coin system one coin at a time: ten bad systems, one after the other, can become a good system with one more coin.

## Still open, as far as we found

- Part 1 for 10 coins. (Nistal proved that 7 coins are not possible.)
- Part 2 (9 coins).
- Part 3 for 8 and 11 coins.
