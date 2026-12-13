# Formalization of Erdős Problem #588 Lower Bounds (Solymosi–Stojaković, Grünbaum, Kárteszi) in Lean 4

**Author:** Ryan Bethencourt  
**Theorems:**
- `Erdos588.erdos_588.variants.solymosi_stojakovic` (Solymosi–Stojaković 2013: $f_k(n) \ge c\, n^{2 - C / \sqrt{\log n}}$ for all $k \ge 4$)
- `Erdos588.erdos_588.variants.grunbaum` (Grünbaum 1976: $f_k(n) \ge c\, n^{1 + 1/(k-2)}$ for all $k \ge 4$)
- `Erdos588.erdos_588.variants.karteszi` (Kárteszi 1963: $f_k(n) \ge c\, n \log n$ for all $k \ge 4$)
- `Erdos588.erdos_588.variants.grunbaum_order` (Disproof of Erdős's speculation that $f_k(n) = O(n^{1 + 1/(k-2)})$ for $k \ge 4$)

Matches `FormalConjectures/ErdosProblems/588.lean` in `google-deepmind/formal-conjectures` at pinned commit `9c07ad104a66d835e6318480010d5c17f940adec`.  
**Lean Version:** `v4.35.0-rc2` (Mathlib `v4.35.0-rc2`)  
**Axioms:** `[propext, Classical.choice, Quot.sound]` (`0 sorry`, `0 native_decide`)

## Mathematical Overview

Let $f_k(n) = \mathrm{numLinesWithPointsMax}\; k\; n$ denote the maximum number of lines containing exactly $k$ points among all sets $S \subset \mathbb{R}^2$ of $n$ points with no $k + 1$ points collinear. While the main conjecture $f_k(n) = o(n^2)$ for $k \ge 4$ remains open, Solymosi and Stojaković (2013) proved that for every $k \ge 4$,
$$f_k(n) \ge c\, n^{2 - C / \sqrt{\log n}},$$
which simultaneously implies Kárteszi's bound $f_k(n) \gg_k n \log n$, Grünbaum's bound $f_k(n) \gg_k n^{1 + 1/(k-2)}$, and refutes Erdős's speculation that $f_k(n) = O(n^{1 + 1/(k-2)})$.

## Proof Architecture (`2,184` lines across 4 modules, max `987` lines/file)

1. **[`Erdos588/Defs.lean`](Erdos588/Defs.lean):** Verbatim definitions `ℝ²`, `NonCollinearFor`, `linesWithPointsFor`, and `numLinesWithPointsMax` matching `FormalConjectures/ErdosProblems/588.lean`.
2. **[`Erdos588/Projection.lean`](Erdos588/Projection.lean):** Elementary polynomial avoidance along the moment curve via `Polynomial.roots` (no measure theory) constructing a linear projection $\pi : \mathbb{R}^D \to \mathbb{R}^2$ that is injective on any finite set $X$ and reflects collinearity of every triple in $X$, paired with parabola-based general-position padding to exact cardinality $n$ and `BddAbove` for `sSup`.
3. **[`Erdos588/Construction.lean`](Erdos588/Construction.lean):** Algebraic proof that any affine line intersects a Euclidean sphere in at most $2$ points; unified Solymosi–Stojaković concentric-sphere Behrend grid construction in $\mathbb{R}^d$ (even $k = 2r$: $r$ concentric spheres) and $\mathbb{R}^{d+1}$ (odd $k = 2r + 1$: $r$ off-hyperplane spheres plus $1$ equatorial sphere in $z_0 = 0$), with box-sphere-residue double pigeonhole yielding `numLinesWithPointsMax_lower_grid`.
4. **[`Erdos588/Asymptotics.lean`](Erdos588/Asymptotics.lean):** Explicit parameter choice $d = \lfloor \sqrt{\log n} \rfloor$ and $m = \lfloor (n / k)^{1/d} \rfloor$ deriving `solymosi_stojakovic`, and immediately deducing `grunbaum`, `karteszi`, and `grunbaum_order`.

## Verification

Verified locally on macOS with `python3 scripts/check-lean-sources.py`, `ruby scripts/validate-formalization.rb`, `lake build`, and `#print axioms` (confirming only `[propext, Classical.choice, Quot.sound]`). Configured with `comparator.json` and `scripts/verify-comparator.sh` for Palomar CI Comparator verification (Lean 4 kernel, `con-ron`, and `NanoDa`):

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake build
lake env lean --stdin <<< 'import Solution
#print axioms Erdos588.erdos_588.variants.solymosi_stojakovic
#print axioms Erdos588.erdos_588.variants.grunbaum
#print axioms Erdos588.erdos_588.variants.karteszi
#print axioms Erdos588.erdos_588.variants.grunbaum_order'
```
