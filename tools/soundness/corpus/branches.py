"""Branches, early exits and the statements that cost nothing."""


def parity(n: int) -> int:
    acc = 0
    for i in range(n):
        if i % 2 == 0:
            acc += i
        else:
            acc -= 1
            acc += 2
    return acc


def ladder(n: int) -> int:
    acc = 0
    for i in range(n):
        if i % 3 == 0:
            acc += 1
        elif i % 3 == 1:
            acc += 2
        else:
            acc += 3
    return acc


def early(n: int) -> int:
    for i in range(n):
        if i == 3:
            return i
    return -1


def either(flag: bool, n: int, m: int) -> int:
    acc = 0
    if flag:
        for i in range(n):
            acc += 1
    else:
        for j in range(m):
            for k in range(m):
                acc += 1
    return acc


def documented(n: int) -> int:
    """A docstring costs nothing, and neither does `pass`."""
    acc = 0
    for i in range(n):
        pass
    return acc


def guarded(n: int) -> int:
    if n > 100:
        raise ValueError("too large")
    acc = 0
    for i in range(n):
        acc += i
    return acc


def protected(n: int) -> int:
    acc = 0
    try:
        for i in range(n):
            acc += i
    except ValueError:
        acc = -1
    finally:
        acc += 1
    return acc


def constant() -> int:
    a = 1
    b = 2
    return a + b
