"""Reproducible numerical checks of the two-copy fluctuation preprint."""
from itertools import combinations, product
import numpy as np
from reconstruct import graph, covariance, estimate_weights, recover, residual, squared_modes, renyi_two

rng = np.random.default_rng(22517)


def close(x, y, atol=2e-9):
    np.testing.assert_allclose(x, y, atol=atol, rtol=2e-9)


def subsets(d, stop):
    for size in range(stop + 1):
        yield from combinations(range(d), size)


def logdet(K):
    return 2 * np.log(np.diag(np.linalg.cholesky(K))).sum()


def doubled_signal(K, angle):
    """Use the 2d-dimensional wavefunction overlap directly."""
    B = np.kron(np.eye(2), K)
    c, s = np.diag(np.cos(angle)), np.diag(np.sin(angle))
    R = np.block([[c, -s], [s, c]])
    return np.exp((logdet(B) - logdet((B + R.T @ B @ R) / 2)) / 2)


def random_graph(d):
    W = np.triu(10**rng.uniform(-2, 0.4, (d, d)) * (rng.random((d, d)) < 0.65), 1)
    return W + W.T


def inverse_checks():
    errs = []
    for d in range(1, 10):
        for _ in range(8):
            W, U = random_graph(d), random_graph(d)
            K, H = recover(W), recover(U)
            for X, T in [(K, W), (H, U)]:
                np.linalg.cholesky(X)
                close(np.diag(X), 1)
                assert np.all((X - np.eye(d)) <= 0)
                close(2 * covariance(X), np.diag(T.sum(axis=1)) - T)
                errs.append(residual(T, graph(X)))
            G, J = np.linalg.inv(K), np.linalg.inv(H)
            i, j = np.triu_indices(d, 1)
            a, b = -K[i, j], -H[i, j]
            s = np.sqrt(np.maximum(0, a * J[i, j])) - np.sqrt(np.maximum(0, b * G[i, j]))
            B = np.trace((K-H) @ (J-G))
            close(residual(W, U)**2, B / 2 + s @ s)
            loss = logdet((K + H) / 2) - (logdet(K) + logdet(H)) / 2
            assert -1e-10 <= loss <= residual(W, U)**2 / 4 + 1e-9
    print(f"{len(errs)} inverse problems, sizes 1 to 9. Maximum root-weight residual {max(errs):.3g}")
    print("72 sum-of-squares identities and global fidelity bounds passed.")


def cut_checks():
    ncuts = 0
    for d in (4, 6, 8):
        W = random_graph(d)
        K = recover(W)
        G = np.linalg.inv(K)
        for i, j in combinations(range(d), 2):
            y = squared_modes(K, [i, j])
            m2 = np.prod(1 / np.sqrt(y))
            m3 = np.prod(4 / (1 + 3*y))
            close((G[i, i] + G[j, j] - (16 / m3 - 1 - 9 / m2**2) / 3) / 2, W[i, j])
        for A in subsets(d, d):
            v = np.zeros(d)
            v[list(A)] = 1
            y = squared_modes(K, A)
            T = (y-1).sum()
            close(T, v @ W @ (1-v))
            S = np.log(y).sum() / 2
            if A:
                assert np.log1p(T)/2 - 1e-8 <= S <= len(A) * np.log1p(T / len(A))/2 + 1e-8
            for k in range(len(A) + 1):
                t = 2 * np.arccos(np.sqrt(k / (1 + k)))
                signal = doubled_signal(K, v * t)
                close(np.prod(-k-y), (-1)**len(A) * (1+k)**len(A) / signal)
            ncuts += 1
        for _ in range(15):
            theta = rng.normal(size=d)*4
            twist = K * np.cos((theta[:, None] - theta[None, :])/2)
            close(doubled_signal(K, theta), np.exp(logdet(K) - logdet(twist)))
    print(ncuts, "cuts passed the variance, entropy and angle tests. 45 arbitrary joint rotations passed.")


def loops():
    # Mark every step of short rooted walks, summing over all mark strings.
    P = np.array([[0., .1, .08], [.1, 0., .07], [.08, .07, 0.]])
    theta = np.array([.11, -.97, 2.1])
    signal = doubled_signal(np.eye(3)-P, theta)
    logphi, marked = 0j, 0
    for k in range(2, 9):
        marks = np.array(list(product([0., 1.], repeat=k)))
        for v in product(range(3), repeat=k):
            nxt = v[1:] + v[:1]
            intensity = np.prod(P[list(v), list(nxt)]) / k
            if intensity == 0:
                continue
            marks_cf = np.exp(1j * marks @ (theta[list(v)] - theta[list(nxt)])).mean()
            logphi += intensity * (marks_cf - 1)
            marked += len(marks)
    r = np.max(np.abs(np.linalg.eigvalsh(P)))
    tail = 2 * 3 * r**9 / (9 * (1-r))
    err = abs(logphi - np.log(signal))
    assert err <= tail + 1e-12
    print(f"{marked} marked walks. Log-signal error {err:.3g} inside tail bound {tail:.3g}.")


def block(M, s):
    d = len(M)
    return np.block([[np.eye(d), -s*M], [-s*M.T, np.eye(d)]])


def signed_checks():
    H = np.array([[1., 1.], [1., -1.]])
    for w in (.03, 1., 5., 500.):
        K = block(np.ones_like(H), np.sqrt(w / (1 + 4*w)))
        L = block(H, np.sqrt(w / (1 + 2*w)))
        close(covariance(K), covariance(L))
        close(squared_modes(K, [0, 1]), [1., 1 + 4*w])
        close(squared_modes(L, [0, 1]), [1 + 2*w]*2)
    H = np.kron(H, H)
    K, L = block(H, .25), block(H[:, [0, 2, 1, 3]], .25)
    for A in subsets(8, 3):
        close(squared_modes(K, A), squared_modes(L, A))
    purity = [np.exp(-renyi_two(X, (0, 1, 4, 5))) for X in (K, L)]
    close(purity, [36/49, 3/4])
    print("Four-site extremes and eight-site equalities passed. Four-site purities", *purity)
    K = np.eye(4)
    K -= np.diag([2**-.5, .125, 2**-.5], 1) + np.diag([2**-.5, .125, 2**-.5], -1)
    close(graph(K)[1, 2], 1/15)
    close(np.linalg.eigvalsh(np.linalg.inv(K)[1:3, 1:3]).min(), 8/5)
    close(np.linalg.eigvalsh(K[1:3, 1:3]).min(), 7/8)


def ring(m, t, flux):
    P = np.zeros((2*m, 2*m))
    for j in range(m):
        a, b = 2*j, 2*((j+1) % m)
        P[a:a+2, b:b+2] = np.array([[1., 1.], [-1., -1.]]) * (.5 if j else flux*.5)
    P += P.T.copy()
    close(P @ P, np.eye(2*m))
    return np.eye(2*m) - t*P


def rings():
    n = 0
    allcuts = 0
    for m in (4, 6, 8):
        t = .91
        K, L = ring(m, t, 1), ring(m, t, -1)
        for A in subsets(2*m, m-1):
            close(squared_modes(K, A), squared_modes(L, A))
            n += 1
        if m <= 6:
            r = t/(1 + np.sqrt(1-t*t))
            gap = 2*np.log((1+r**m)/(1-r**m))
            for subset in subsets(2*m, 2*m):
                eta = np.prod([int(2*j in subset)-int(2*j+1 in subset) for j in range(m)])
                close(renyi_two(L, subset) - renyi_two(K, subset), gap*eta)
                allcuts += 1
        A = np.arange(0, 2*m, 2)
        for f in (1, -1):
            phi = 2*np.pi*(np.arange(m) + (f == -1) / 2) / m
            close(squared_modes(ring(m, t, f), A), np.sort((1-t*t*np.cos(phi)**2)/(1-t*t)))
        for t in (.99, .99999):
            gap = renyi_two(ring(m, t, -1), A) - renyi_two(ring(m, t, 1), A)
            print(f"Ring m={m}, t={t}, entropy gap {gap:.6f} nats")
    print(allcuts, "cuts verified the signed ring identity for m=4,6.")
    print(n, "smaller subsystems passed across the three rings.")


def sample_check():
    # Exact two-site law as a difference of two independent geometric counts.
    w = 1.
    r = (np.sqrt(1+w)-1)/(np.sqrt(1+w)+1)
    X = rng.geometric(1-r, (2, 210000))
    q = X[0] - X[1]
    W = estimate_weights(np.stack((q, -q), axis=1), groups=21)
    assert abs(W[0, 1]-w) < .05
    K = recover(W)
    print(f"Synthetic count trial, true weight 1, estimate {W[0,1]:.5f}, coupling {-K[0,1]:.5f}")


if __name__ == "__main__":
    print("NumPy", np.__version__, "seed 22517")
    inverse_checks()
    cut_checks()
    loops()
    signed_checks()
    rings()
    sample_check()
    print("All numerical checks passed.")
