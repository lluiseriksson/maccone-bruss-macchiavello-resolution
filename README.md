# Dimension-Dependent Resolution of the Maccone-Bruss-Macchiavello Complementary Pearson-Correlation and Conditional-Probability Conjectures

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the manuscript (`paper/main.tex`, `paper/main.pdf`) and four accompanying verification/corroboration software layers classifying all three separability conjectures from:

> L. Maccone, D. Bruss, and C. Macchiavello, *"Complementarity and correlations"*, *Phys. Rev. Lett.* **114**, 130401 (2015) (`arXiv:1408.6851`),

building on prior Pearson-correlation work by S. Tserkis, S. M. Assad, A. Conti, and M. Z. Win (*Phys. Lett. A* **519**, 129635, 2024) and the covariance-matrix framework of O. Gittsovich, O. Gühne, P. Hyllus, and J. Eisert (*Phys. Rev. A* **78**, 052319, 2008).

## Summary of Results

1. **Theorem 1 ($d = 2$, Pearson 2-MUB and 3-MUB):** For every separable two-qubit state with positive local variances and any pairwise complementary nondegenerate qubit observables, $|\mathcal{C}_{AB}| + |\mathcal{C}_{CD}| + |\mathcal{C}_{EF}| \le 1$, implying $|\mathcal{C}_{AB}| + |\mathcal{C}_{CD}| \le 1$ and $|\mathcal{C}_{AB}\mathcal{C}_{CD}| \le 1/4$.
2. **Theorem 2 ($d = 2$, Conditional Probabilities 2-MUB and 3-MUB):** For every separable two-qubit state with strictly positive Bob marginals, $|\mathcal{S}_{AB} - 1| + |\mathcal{S}_{CD} - 1| + |\mathcal{S}_{EF} - 1| \le 1$, implying $1 \le \mathcal{S}_{AB} + \mathcal{S}_{CD} \le 3$ and $2 \le \mathcal{S}_{AB} + \mathcal{S}_{CD} + \mathcal{S}_{EF} \le 4$.
3. **Theorem 3 (All $d \ge 3$, Pearson Refutations and Ceiling Saturation):** For canonical linear Fourier observables, explicit rank-2 symmetric separable states violate both $|\mathcal{C}_{AB}| + |\mathcal{C}_{CD}| \le 1$ and $|\mathcal{C}_{AB}\mathcal{C}_{CD}| \le 1/4$ in every dimension $d \ge 3$ (exact over $\mathbb{Q}$ at $d = 3, 4$; certified by rational interval arithmetic for $5 \le d \le 44$; proved analytically for all $d \ge 45$), asymptotically saturating the maximally entangled limits $2 - O(1/d) \to 2$ and $1 - O(1/d) \to 1$.
4. **Theorem 4 (All $d \ge 3$, Conditional-Probability Lower Bound and Prime/Composite Dichotomy):** An explicit rank-2 rational separable state achieves $\mathcal{S}_{AB} + \mathcal{S}_{CD} = \frac{2}{3d+2} + \frac{2}{d} \le \frac{28}{33} < 1$ for every $d \ge 3$ ($\varepsilon \to 0^+$ limit $2/d \to 0$). Exact $\mathcal{S}_{AB} + \mathcal{S}_{CD} = 0$ with positive marginals is attained via shifted Dirac combs in every composite dimension $d = ab$ ($a, b \ge 2$), whereas it is impossible for $(I, F_p)$ in every prime dimension $d = p$ by Tao's uncertainty principle.
5. **Theorem 5 (All $d \ge 4$, Conditional-Probability Upper Bound and Composite Flag Projection):** Explicit three-scale hierarchical separable states achieve $\mathcal{S}_{AB} + \mathcal{S}_{CD} > d + 1$ in every dimension $d \ge 4$ (certified at finite $\varepsilon = 10^{-4}$ for $4 \le d \le 14$; proved analytically for all $d \ge 15$ via Golden-Ratio discrete Poisson summation and a $2 \times 2$ Rayleigh bound). In every composite dimension $d = ab$ ($a, b \ge 2$), a four-scale Dirac-comb flag cascade achieves $\sup_{\rho \in \mathcal{S}_{\mathrm{sep}}}(\mathcal{S}_{AB} + \mathcal{S}_{CD}) \ge d + 1 + \sqrt{(1 - 1/a)(1 - 1/b)}$. The isolated two-qutrit upper-bound question $\mathcal{S}_{AB} + \mathcal{S}_{CD} \le 4$ at $d = 3$ remains open.

## Verification Layers

- **Layer 1 (`verify/verify_zero_float.py`):** Zero-float AST `(0, 0, 0)` exact-$\mathbb{Q}$ and rational interval certification suite.
- **Layer 2 (`verify/hp_check.py`):** Independent 55-digit `mpmath` complex Fourier-matrix recomputation, asymptotic examples ($d = 50, 100$), and full-rank depolarized perturbations.
- **Layer 3 (`tests/test_adversarial.py`):** Adversarial `pytest -W error` suite including AST audit, random separable checks, entangled negative controls, separability tests, and manuscript digit-for-digit parity checks.
- **Layer 4 (`lean/MacconeResolution.lean`, `lean/AuditAxioms.lean`):** Pure-`Init` Lean 4.36.0 formalization (`-DwarningAsError=true`) of 12 core cleared-denominator integer theorems with standard axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$ and zero `sorry`, `admit`, `native_decide`, or `Classical.choice`.

## Reproducing All Checks

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -v -W error
cd lean && lake build && lake env lean AuditAxioms.lean
```
