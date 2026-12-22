"""Inverse of the graph map for canonical Gaussian precisions. NumPy only.

The algorithms are for small and moderate, well-conditioned examples.
The proof uses exact real matrices and does not require a particular solver.
"""

import numpy as np


def graph(K):
    """Return off-diagonal -K_ij (K^{-1})_ij, zero diagonal."""
    K = np.asarray(K, float)
    W = -K * np.linalg.inv(K)
    np.fill_diagonal(W, 0.0)
    return (W + W.T) / 2


def covariance(K):
    """Two-copy measurement covariance from the one-copy contractions."""
    K = np.asarray(K, float)
    C = (K * np.linalg.inv(K) - np.eye(len(K))) / 2
    return (C + C.T) / 2


def estimate_weights(counts, groups=1):
    """Estimate a symmetric nonnegative graph from repeated two-copy readouts.

    counts[trial, site] is the signed difference of circular-mode occupations.
    Rows must be independent trials for the probability guarantee in the paper.
    """
    X = np.asarray(counts, float)
    if X.ndim != 2 or not len(X) or not np.isfinite(X).all():
        raise ValueError("Expected a nonempty finite trial-by-site array.")
    if not isinstance(groups, int) or groups <= 0 or not groups % 2 or len(X) % groups:
        raise ValueError("Use a positive odd number of equal-sized groups.")
    C = np.median([Y.T @ Y / len(Y) for Y in np.split(X, groups)], axis=0)
    W = np.maximum(0.0, -2 * C)
    np.fill_diagonal(W, 0.0)
    return W


def residual(W, U):
    """Euclidean distance between the two square-root vectors on unordered edges."""
    i, j = np.triu_indices(len(W), 1)
    return np.linalg.norm(np.sqrt(np.maximum(W[i, j], 0)) -
                          np.sqrt(np.maximum(U[i, j], 0)))


def recover(W, tol=1e-10, maxiter=150):
    """Return a canonical precision with a verified numerical graph residual.

    Minimize -log(det K)/2 - sum W_ij log(-K_ij) on active unordered edges.
    The Hessian is dense in those edges. No numerical regularizer is added.
    Raise ArithmeticError if convergence to the requested tolerance fails.
    """
    W = np.asarray(W, float)
    if (W.ndim != 2 or W.shape[0] != W.shape[1] or not np.isfinite(W).all()
            or (W < 0).any() or not np.allclose(W, W.T, rtol=1e-13, atol=0)
            or np.any(np.diag(W) != 0)):
        raise ValueError("Expected a finite, nonnegative symmetric graph with zero diagonal.")
    d = len(W)
    i, j = np.nonzero(np.triu(W, 1))
    w = W[i, j]
    if not w.size:
        return np.eye(d)

    def precision(x):
        K = np.eye(d)
        K[i, j] = K[j, i] = -x
        return K

    def evaluate(x):
        K = precision(x)
        chol = np.linalg.cholesky(K)
        value = -np.log(np.diag(chol)).sum() - np.dot(w, np.log(x))
        G = np.linalg.inv(K)
        grad = G[i, j] - w / x
        return K, G, value, grad

    x = np.sqrt(w)
    x /= max(1.0, 2 * np.sqrt(W).sum(axis=1).max())
    for _ in range(maxiter):
        K, G, obj, grad = evaluate(x)
        if residual(W, graph(K)) <= tol:
            return K
        hess = (G[np.ix_(i, i)] * G[np.ix_(j, j)]
                + G[np.ix_(i, j)] * G[np.ix_(j, i)] + np.diag(w / x**2))
        step = np.linalg.solve(hess, -grad)
        slope = grad @ step
        scale = 1.0
        for _ in range(60):
            y = x + scale * step
            if np.all(y > 0):
                try:
                    _, _, trial, g = evaluate(y)
                except np.linalg.LinAlgError:
                    pass
                else:
                    # Near the solution the decrease can round to zero.
                    if (trial <= obj + 1e-4 * scale * slope or
                            (trial <= obj + 5e-14 * (1 + abs(obj))
                             and np.linalg.norm(g) < np.linalg.norm(grad))):
                        x = y
                        break
            scale *= 0.5
        else:
            break
    err = residual(W, graph(precision(x)))
    raise ArithmeticError(f"Graph residual {err:g} exceeds {tol:g}. Check conditioning.")


def squared_modes(K, A):
    """Squared symplectic spectrum of the reduction to the indices A."""
    K = np.asarray(K, float)
    a = np.asarray(list(A), dtype=int)
    if a.size == 0:
        return np.empty(0)
    idx = np.ix_(a, a)
    B = np.linalg.cholesky(np.linalg.inv(K)[idx])
    M = B.T @ K[idx] @ B
    return np.linalg.eigvalsh((M + M.T) / 2)


def renyi_two(K, A):
    return 0.5 * np.log(squared_modes(K, A)).sum()


if __name__ == "__main__":
    # Two sites per side. The four across-cut weights are 1, giving T = 4.
    W = np.kron([[0., 1.], [1., 0.]], np.ones((2, 2)))
    K = recover(W)
    print("Recovered precision\n", K)
    print("Edge amplitude residual", residual(W, graph(K)))
    print("Squared modes of sites 0,1", squared_modes(K, [0, 1]))
    print("Renyi-2 entropy in nats", renyi_two(K, [0, 1]))
