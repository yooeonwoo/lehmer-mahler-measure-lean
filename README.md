# Smyth's Theorem and Odd-Coefficient Non-Reciprocal Mahler Measure Bounds in Lean 4

A complete, `sorry`-free Lean 4 (`v4.35.0-rc2` / Mathlib `v4.35.0-rc2`) formalization of both solved Mahler measure lower bounds in [`FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean):

1. **Smyth's Theorem (1971)** — `LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.not_reciprocal`:
   Every irreducible non-reciprocal polynomial $f \in \mathbb{Z}[X]$ with $M(f) > 1$ satisfies
   $$M(f) \ge M(X^3 - X - 1) = \theta \approx 1.324717957\dots$$
2. **Non-Reciprocal Odd-Coefficient Bound** — `LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.odd`:
   Every integer polynomial $f \in \mathbb{Z}[X]$ with $M(f) > 1$, $f^* \ne \pm f$, and all coefficients up to $\deg f$ odd satisfies
   $$M(f) \ge M(X^2 - X - 1) = \frac{1 + \sqrt{5}}{2} \approx 1.618033988\dots$$

## Proof Overview

- **`LehmerMahler/Smyth.lean`:** Computes $M(X^3 - X - 1) = \theta$, reduces to monic $f$ with $|f(0)| = 1$ and no unit-circle roots, proves real-Taylor orthogonality $\sum_{n=0}^\infty a_n a_{n+m} = \delta_{m,0}$ for conjugation-symmetric holomorphic functions of unit modulus on $|z|=1$, constructs the Blaschke/Schur transforms $g, h, g_1, h_1$ with $G = C H$, and closes both Case A (3-term Toeplitz inequality) and Case B (weighted AM-GM + polynomial certificate) to obtain $d^3 + d^2 \le 1$ ($d = 1/M(f)$).
- **`LehmerMahler/OddCoeffs.lean`:** Computes $M(X^2 - X - 1) = \varphi$, splits complex roots into $|z| < 1$, $|z| = 1$, and $|z| > 1$, proves the unit-circle factor $f_0$ is self-reciprocal and cancels from $f/f^*$, deduces from odd coefficients that $C - 1 \in 2\mathbb{Z}[[X]] \setminus \{0\}$ has $|c_k| \ge 2$, and concludes $2d \le |c_k|d = |a_k - b_k| \le 2(1 - d^2)$, i.e. $d^2 + d \le 1$.

## Verification

```bash
lake build
lake env leanchecker Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

Only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) are used.

## References

- Christopher J. Smyth, *On the product of the conjugates outside the unit circle of an algebraic integer*, Bull. London Math. Soc. 3 (1971), 169–175, doi:10.1112/blms/3.2.169.
- Peter Borwein, Edward Dobrowolski, and Michael J. Mossinghoff, *Lehmer's problem for polynomials with odd coefficients*, Ann. of Math. 166 (2007), 347–366, doi:10.4007/annals.2007.166.347.
