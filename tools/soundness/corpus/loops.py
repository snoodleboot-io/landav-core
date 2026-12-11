"""Counted loops: the shapes whose bounds are size-dependent and complete."""


def rectangle(n: int, m: int) -> int:
    total = 0
    for i in range(n):
        for j in range(m):
            total += 1
    return total


def triangle(n: int) -> int:
    total = 0
    for i in range(n):
        for j in range(i):
            total += j
    return total


def offset_range(n: int) -> int:
    total = 0
    for i in range(2, n):
        total += i
    return total


def strided(n: int) -> int:
    count = 0
    for i in range(0, n, 3):
        count += 1
    return count


def descending(n: int) -> int:
    count = 0
    for i in range(n, 0, -1):
        count += i
    return count


def cube(n: int) -> int:
    total = 0
    for i in range(n):
        for j in range(n):
            for k in range(n):
                total += 1
    return total


def sequential(n: int, m: int) -> int:
    a = 0
    for i in range(n):
        a += 1
    for j in range(m):
        a += 2
    return a


def countdown(n: int) -> int:
    while n > 0:
        n -= 1
    return n


def count_up(n: int) -> int:
    i = 0
    while i < n:
        i += 1
    return i


def halving(n: int) -> int:
    steps = 0
    while n > 1:
        n = n // 2
        steps += 1
    return steps


def doubling(n: int) -> int:
    i = 1
    while i < n:
        i = i * 2
    return i
