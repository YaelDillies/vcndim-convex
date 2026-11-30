# VCₙ dimension of convex sets in ℝⁿ⁺¹

This repository investigates the VCₙ dimension of convex sets in ℝⁿ⁺¹.

For every convex set `C ⊆ ℝ^(n+1)`, it proves the explicit estimates

```text
VC(C)   ≤ 3                          for n = 1,
VC₂(C) ≤ 2                          for n = 2,
VCₙ(C) ≤ 2 ^ (2 ^ (n + 1) + 2) - 1  for n ≥ 3.
```

The first two bounds are sharp. We conjecture the true value for the third bound is actually 2.

### The bound VC ≤ 3

The planar case has a direct geometric proof (`VCNDimConvex/BoundOne.lean`).  Suppose translates of
a convex set `C ⊆ ℝ²` shatter four points `x₁, …, x₄`.  If one point lies in the convex hull of the
other three, the translate that cuts out those three also contains the fourth.  Otherwise, by
Radon's lemma, two segments meet, say `[x₁, x₃]` and `[x₂, x₄]`.  Let `y₁₃` and `y₂₄` be the
translates cutting out `{1, 3}` and `{2, 4}`.  Of the eight points `y₁₃ + aᵢ` and `y₂₄ + aᵢ`,
exactly four lie in `C`.  Write `y₁₃ - y₂₄` in the basis `x₃ - x₁`, `x₄ - x₂`.  Its quadrant, and
one linear inequality, determine a point that should lie outside `C` but is a convex combination
of three points that lie in `C`.  When the two segments are parallel, an endpoint of one segment
lies in the other.

### The bound VC₂ ≤ 2

The proof (`VCNDimConvex/BoundTwo.lean`) uses only explicit convex combinations.  Suppose
translates of a convex set `C ⊆ ℝ³` shatter a `3 × 3` grid `uᵢ + vⱼ`.

1. If a `2 × 3` subgrid lies in a plane, one of its six points is a convex combination of the other
   five.  Then the translate cutting out those five also contains the sixth.
2. So `u` and `v` each span a plane, and the two planes are distinct.  An invertible linear map
   followed by a translation, a relabelling, a shear and a rescaling gives the normal form
   `u = ((a₀, 0, 1), 0, (a₂, 0, 1))`, `v = ((0, b₀, c), 0, (0, b₂, c))`, with `a₀ < 0 < a₂`,
   `b₀ < 0 < b₂` and `c > 0`.  The sign of `c` is forced because otherwise the centre is a convex
   combination of the four edge midpoints.
3. Let `y₁` and `y₂` be the translates cutting out the complements of `{(1, 0), (1, 2)}` and
   `{(0, 1), (2, 1)}`.  Compare the third coordinate of `y₁ - y₂` with an explicit piecewise
   linear function of its first two coordinates.  In each of the four cases this exhibits one of
   the excluded points as a convex combination of four included ones.

The `3 × 3` grid cannot be replaced by a `2 × 3` grid.  Translates of a polytope cut out by
thirteen integer halfspaces shatter
`{0, 1000 e₀} + {0, 1000 e₁, 1000 e₂}`, and this is checked by kernel
computation (`VCNDimConvex/Regression/ShatterTwoByThree.lean`).

### The bound VCₙ ≤ 2^(2^(n+1)+2) - 1

The general bound rests on a bound on convexly independent index sets
(`VCNDimConvex/ConvexIndependentGeneral.lean`).  The proof inducts on the number of families of the
array.  The induction also tracks a subspace `W` that
every exposing functional must annihilate.  Two fibres over the first family differ by an offset
`u`.  The two exposing functionals of a shared tail have opposite signs on `u`, so a combination of
them also annihilates `u`.  The shared tails therefore form an instance with one family fewer and
the subspace `W ⊔ ℝu`.  When one family is left, `W` is a hyperplane.  The functionals annihilating
it are proportional, so they expose at most two points.  A Cauchy–Schwarz count at each step gives

```text
V(0, m) = 2,    V(r+1, m) = m^(r+1) + ⌊√(m^(r+1) · m² · V(r, m))⌋.
```

At `m = 2^(2^(n+1)+2)`, `V(n, m)` is at most a quarter of the `m^(n+1)` grid points.  A weighted
binomial count (weights `1` and `2`) bounds the small subsets, and the direct sign-pattern count
bounds the rest.  Every numerical step is an elementary inequality valid for all `n ≥ 2`, so no
certificate is needed (`VCNDimConvex/BoundGeneral.lean`).  For `n = 1` these estimates fail, and
the bound follows from the planar bound 3 above.

## Credits and AI use

The bound `VC₂ ≤ 2` and the `2 × 3` shattering certificate are due to
[n1ghtr1der365](https://github.com/n1ghtr1der365/vcdim-convex-r3), developed in a human-guided
workflow with Google Antigravity (Gemini 4 Neon).

The general bound was originally proved and formalised by
[Kenta Kitamura](https://github.com/KitaKen1) using ChatGPT GPT-6 Astra and Codex GPT-6 Astra.

All code was further cleaned up and integrated with other libraries by Yaël Dillies
using various versions of Claude.