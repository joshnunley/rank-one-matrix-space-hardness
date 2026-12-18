"""Reproduce Section 2 with integer arithmetic modulo 29. No dependencies."""
from itertools import combinations

P, N, T, GAMMA = 29, 5, 2, 2
B = (N - 1) // T    # Extension degree is 1.
ALL = range(N)


def kernel(rows, width):
    """Basis of the nullspace by reduced row elimination over F_29."""
    a = [[x % P for x in row] for row in rows]
    pivots = []
    for j in range(width):
        r = len(pivots)
        i = next((k for k in range(r, len(a)) if a[k][j]), None)
        if i is None:
            continue
        scale = pow(a[i][j], -1, P)
        a[i], a[r] = a[r], [x * scale % P for x in a[i]]
        for k, row in enumerate(a):
            if k != r:
                a[k] = [(x - row[j] * y) % P for x, y in zip(row, a[r])]
        pivots.append(j)
    for j in sorted(set(range(width)) - set(pivots)):
        v = [0] * width
        v[j] = 1
        for i, pivot in enumerate(pivots):
            v[pivot] = -a[i][j] % P
        yield v


def block(i):
    for a in range(B):
        yield [pow(GAMMA, (i * B + a) * j, P) for j in ALL]


def rank_one(H):
    # A factor v supported inside S and a nonzero u passing all of S
    # give u v^t. Every rank-one solution occurs for its actual support.
    for size in range(1, N + 1):
        for S in combinations(ALL, size):
            R = [[row[i] for i in S] for row in H]
            V = next(kernel(R, size), None)
            U = next(kernel([row for i in S for row in block(i)], N), None)
            if U and V:
                yield S, U, V


def check(H, M):
    cols = list(zip(*M))
    for row in M:
        for h in H:
            assert sum(x * y for x, y in zip(row, h)) % P == 0
    for i, col in enumerate(cols):
        for test in block(i):
            assert sum(x * y for x, y in zip(col, test)) % P == 0
    return N - len(list(kernel(M, N)))


def first_four(H):
    # Solve for a matrix with last column zero. Unknowns are in row order.
    equations = []
    for j in ALL:
        for h in H:
            equations.append([h[i] if k == j else 0 for k in ALL for i in ALL])
        equations.append([int(k == j and i == N - 1) for k in ALL for i in ALL])
    for i in ALL:
        for test in block(i):
            equations.append([test[j] if k == i else 0 for j in ALL for k in ALL])
    v = next(kernel(equations, N * N))
    return [v[i:i+N] for i in range(0, N * N, N)]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to check the assertions.")
    assert len({pow(GAMMA, j, P) for j in range(N*N)}) == N*N
    H1 = [[1]*N, [0, 0, 2, 3, 4]]
    H2 = [[1]*N, [0, 1, 2, 3, 4]]
    u = [6, 25, 12, 14, 1]
    assert [s for s, _, _ in rank_one(H1)] == [(0, 1)]
    assert check(H1, [[x, -x, 0, 0, 0] for x in u]) == 1
    print("First code has minimum rank 1, supported on columns 0 and 1.")
    assert list(rank_one(H2)) == []
    witness = first_four(H2)
    assert check(H2, witness) == 2
    print("Second code has minimum rank 2. A witness is")
    for row in witness:
        print(" ".join(f"{x:2}" for x in row))
