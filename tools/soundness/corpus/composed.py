"""Same-module callees, whose cost the engine composes into the caller."""


def inner(n: int) -> int:
    acc = 0
    for i in range(n):
        acc += 1
    return acc


def outer(n: int) -> int:
    a = inner(n)
    b = inner(n)
    return a + b


def nested_call(n: int, m: int) -> int:
    acc = 0
    for i in range(m):
        acc += inner(n)
    return acc


def returns_call(n: int) -> int:
    return inner(n)
