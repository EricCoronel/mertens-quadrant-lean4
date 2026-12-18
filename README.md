---
modified: 2026-12-18T16:03:36-03:00
---
# A First-Quadrant $L^2$-Energy Equivalence for the Mertens Function and an Orthogonal Obstruction for Odd Rademacher Waves


**Author:** Eric N. Coronel  
**ORCID:** [0009-0003-3132-7882](https://orcid.org/0009-0003-3132-7882)  
**Toolchain:** Lean `v4.38.0-rc1` + Mathlib  
**Verification Status:** Complete — 0 errors, 0 warnings, 0 `sorry`, standard Mathlib axioms only.

---

## Overview

This repository contains a machine-verified Lean 4 / Mathlib formalization (`FareySmithJordan.lean`) of a geometric-spectral reformulation of the critical Mertens bound $|B(N)| = O_\varepsilon(N^{1/2+\varepsilon})$ (equivalent to the Riemann Hypothesis) on the first quadrant $[0, 1/4]$, together with an exact $L^2([0, 1/4])$ orthogonal obstruction theorem for odd Rademacher echoes.

Specifically, the formalization proves:

1. **First-Quadrant Reduction:** Every Möbius sum $B(N) = \sum_{n=1}^N \mu(n)$ reduces to odd integers in $(N/2, N]$ and is represented exactly by
   $$B(N) = 4\pi \int_0^{1/4} \sin(2\pi\xi)\,\Delta_{\mathrm{Flow}}(N, \xi)\,d\xi.$$
2. **Exact Rademacher Decomposition & Smith–Jordan Kernel:** On $[0, 1/4)$, $\Delta_{\mathrm{Flow}}(N, \xi) = \frac{1}{2}B(N) + Z_{\mathrm{Fast}}(N, \xi) + Z_{\mathrm{Echo}}(N, \xi)$, where odd Rademacher waves satisfy
   $$\int_0^{1/4} s_{\mathrm{Rad}}(2c_1\xi)\,s_{\mathrm{Rad}}(2c_2\xi)\,d\xi = \frac{1}{16}\frac{\gcd(c_1, c_2)^2}{c_1 c_2}.$$
3. **Franel–Landau-Type Equivalence (`mertens_iff_quadrant_energy`):**
   $$\bigl(\forall \varepsilon > 0,\ |B(N)| = O_\varepsilon(N^{1/2+\varepsilon})\bigr) \iff \bigl(\forall \varepsilon > 0,\ \int_0^{1/4} \Delta_{\mathrm{Flow}}(N, \xi)^2\,d\xi = O_\varepsilon(N^{1+2\varepsilon})\bigr).$$
4. **Orthogonal Obstruction (`level_zero_orthogonal_obstruction_sqrt`):** Every odd Rademacher wave $s_{\mathrm{Rad}}(2c\xi)$ with $c \ge 3$ is orthogonal to $\sin(2\pi\xi)$ on $[0, 1/4]$, yielding the uniform lower bound
   $$\left\|s_{\mathrm{Rad}}(2\cdot) - \sum_{c \in S} w_c\,s_{\mathrm{Rad}}(2c\cdot)\right\|_{L^2([0, 1/4])} \ge \frac{\sqrt{2}}{2\pi}$$
   for every finite set $S$ of odd integers $c \ge 3$ and every weight function $w$.

---

## Theorem Map

| Lean 4 Declaration (`FareySmithJordan.*`) | Mathematical Statement |
| --- | --- |
| `primality_criterion_omega` | For $n > 1$, $n$ is prime $\iff \lvert\Omega_n\rvert = n - 1$. |
| `ramanujan_projection_eq_moebius` | $R(n) = \sum_{k \in \Omega_n} \cos(2\pi k / n) = \mu(n)$ for $n \ge 1$. |
| `reflection_moebius_four`, `reflection_moebius_two_odd` | $\mu(4m) = 0$ and $\mu(2m) = -\mu(m)$ for odd $m$. |
| `mertens_reduction_odd_octave` | $B(N) = \sum_{N/2 < m \le N,\, m\text{ odd}} \mu(m)$. |
| `quadrant_integral_exact` | $B(N) = 4\pi \int_0^{1/4} \sin(2\pi\xi)\,\Delta_{\mathrm{Flow}}(N, \xi)\,d\xi$ for $N \ge 2$. |
| `mertens_sum_div_eq_one` | Classical Mertens identity $\sum_{k=1}^x B(x/k) = 1$. |
| `odd_subfrontier_cancellation` | $\sum_{1 \le c \le N,\, c\text{ odd}} B(N/c) = 0$ for $N \ge 2$. |
| `rademacher_pointwise_decomp` | $\Delta_{\mathrm{Flow}}(N, \xi) = \frac{1}{2}B(N) + Z_{\mathrm{Fast}}(N, \xi) + Z_{\mathrm{Echo}}(N, \xi)$ on $[0, 1/4)$. |
| `contraction_gamma_lt_one` | $\gamma_{1/2} = \sum_{k=0}^\infty (2k+3)^{-3/2} < 1$. |
| `rademacher_inner_product` | $\int_0^{1/4} s_{\mathrm{Rad}}(2c_1\xi)\,s_{\mathrm{Rad}}(2c_2\xi)\,d\xi = \frac{1}{16}\frac{\gcd(c_1,c_2)^2}{c_1 c_2}$. |
| `smith_jordan_echo_bound` | Inductive echo energy bound $\int_0^{1/4} Z_{\mathrm{Echo}}(N, \xi)^2\,d\xi \le A^2 N(\ln N + 2)$. |
| `zfast_energy_bound` | Unconditional fast-zone bound $\int_0^{1/4} Z_{\mathrm{Fast}}(N, \xi)^2\,d\xi \le N/16$. |
| `unimodular_contact_forces_alternation` | Unimodular adjacency $j_2 m_1 - j_1 m_2 = 1$ forces $(-1)^{j_1}(-1)^{j_2} = -1$. |
| `mertens_le_sqrt_quadrant_energy` | $\lvert B(N)\rvert \le \pi\sqrt{2}\sqrt{\mathrm{QuadrantEnergy}(N)}$ for $N \ge 2$. |
| `mertens_iff_quadrant_energy` | `HypothesisMertens ↔ HypothesisQuadrantEnergy`. |
| `rademacher_orthog_sin` | $\int_0^{1/4} \sin(2\pi\xi)\,s_{\mathrm{Rad}}(2c\xi)\,d\xi = 0$ for odd $c \ge 3$. |
| `level_zero_orthogonal_obstruction_sqrt` | $L^2([0, 1/4])$ distance from $s_{\mathrm{Rad}}(2\cdot)$ to odd echoes $c \ge 3$ is $\ge \sqrt{2}/(2\pi)$. |


---

## Local Build & Axiom Verification

Requires [elan](https://github.com/leanprover/elan) (Lean 4 toolchain manager).

```bash
# 1. Fetch precompiled Mathlib oleans (recommended to avoid compiling Mathlib from scratch)
lake exe cache get

# 2. Build and verify the formalization
lake build

# 3. Audit axioms for all 22 public theorems (should print only propext, Classical.choice, Quot.sound)
lake env lean Audit.lean
```

---

## Citation

If you use this formalization, please cite it using `CITATION.cff` or the BibTeX entry below (update the DOI field once archived on Zenodo):

```bibtex
@software{coronel_2026_mertens_quadrant,
  author       = {Coronel, Eric N.},
  title        = {{A First-Quadrant $L^2$-Energy Equivalence for the Mertens Function and an Orthogonal Obstruction for Odd Rademacher Waves}},
  year         = 2026,
  month        = dec,
  version      = {1.0.0},
  license      = {Apache-2.0},
  note         = {ORCID: 0009-0003-3132-7882}
}
```

## License

Licensed under the Apache License, Version 2.0. See [`LICENSE`](LICENSE) for details.
