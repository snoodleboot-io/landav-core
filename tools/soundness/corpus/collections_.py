"""Walking collection parameters, counted by their length."""

from typing import Sequence


def total(items: list[int]) -> int:
    s = 0
    for x in items:
        s += x
    return s


def pairs(items: list[int]) -> int:
    count = 0
    for x in items:
        for y in items:
            count += 1
    return count


def by_index(items: Sequence[int]) -> int:
    s = 0
    for i in range(len(items)):
        s += i
    return s


def zipped_lengths(left: list[int], right: list[int]) -> int:
    s = 0
    for x in left:
        s += 1
    for y in right:
        s += 1
    return s


def first_negative(items: list[int]) -> int:
    for x in items:
        if x < 0:
            return x
    return 0


def letters(word: str) -> int:
    n = 0
    for ch in word:
        n += 1
    return n


def fixed(items: tuple[int, ...]) -> int:
    s = 0
    for x in items:
        s += 1
    return s
