module

public import VCNDimConvex.Basic

/-!
# A convex polytope in ℝ³ whose translates shatter a `2 × 3` additive grid

`VCNDimConvex.explicit_bound_two` shows that translates of a convex set in `ℝ³` never shatter a
`3 × 3` additive grid `{uᵢ + vⱼ}`. This file kernel-checks that `3 × 3` cannot be replaced by
`2 × 3`: translates of the polytope `C` below, cut out by thirteen integer halfspaces, shatter the
grid `{0, 1000 e₀} + {0, 1000 e₁, 1000 e₂}`.

Membership is reduced to integer inequalities, and all `64 · 6` membership patterns are checked
by `decide +kernel`. The certificate is `cert_2x3.json` from
[n1ghtr1der365/vcdim-convex-r3](https://github.com/n1ghtr1der365/vcdim-convex-r3).
-/

public section

namespace VCNDimConvex.Regression.ShatterTwoByThree

/-- The halfspaces `a x + b y + c z ≤ d` defining `C`, as tuples `(a, b, c, d)`. -/
def halfspaces : List (ℤ × ℤ × ℤ × ℤ) := [
  (171, 747, 643, 814186),
  (125, -665, -736, 1524552),
  (-869, 490, -73, 1055144),
  (925, -372, -76, 1299050),
  (-741, -670, -48, 2017856),
  (-40, -790, 612, 3985442),
  (-998, -29, 61, 1398992),
  (-673, 730, 117, 1102653),
  (154, -975, 158, 2882115),
  (995, 0, 102, 1844406),
  (197, -105, -975, 4438546),
  (-252, -949, -191, 1957855),
  (-95, -526, -845, 1972959)]

/-- The translates, indexed by the bitmask of the subset they cut out. -/
def translates : List (ℤ × ℤ × ℤ) := [
  (10000000, 10000000, 10000000), (626, -14, 467), (144, -2635, 1850), (174, -2374, 2611),
  (1343, 2860, -4838), (596, -207, 302), (518, -1375, -1352), (940, -19, -821),
  (-1728, -818, 1769), (-486, -282, 1076), (-995, -2251, 2858), (-514, -2239, 2749),
  (-1259, 87, 354), (-409, 315, -136), (-1112, -2037, 2723), (-160, -414, 628),
  (-1367, -2753, 1917), (1273, 3322, -4507), (-553, -2578, 2337), (-244, -2380, 2499),
  (1182, 2411, -4279), (1156, 2244, -3663), (-257, -1871, -705), (-117, -1972, 1484),
  (-1328, -2330, 2682), (1247, 3259, -4349), (-974, -2334, 2580), (-508, -2355, 2640),
  (1258, 3026, -4422), (1219, 2977, -4082), (-518, -2427, 2149), (-469, -2395, 2268),
  (-548, 1764, -3680), (1166, 3311, -4527), (-1133, -1808, -1449), (-247, -2243, 2666),
  (-575, 477, -3389), (1022, 1964, -2642), (-528, -1211, -1890), (277, -562, 534),
  (-637, 1346, -2177), (-1307, -758, 1141), (-1179, -2066, 2697), (-1254, -1300, 1800),
  (-1237, 97, 170), (-474, 307, -304), (-1087, -2053, 2614), (-268, -524, 614),
  (-1718, -1233, -1427), (-1460, -909, -1426), (-1138, -1852, -834), (-1376, -1424, -920),
  (-640, -123, -2392), (-761, -229, -1918), (-559, -938, -1614), (-556, -932, -1263),
  (-1621, -1353, 465), (-1323, -876, 778), (-1106, -2074, 943), (-1276, -1270, 1436),
  (-1016, 209, -1822), (-437, 455, -1201), (-593, -2083, 389), (-577, -1013, -162)]

/-- The polytope cut out by `halfspaces`. -/
def C : Set (Point 3) :=
  {p | ∀ h ∈ halfspaces, (h.1 : ℝ) * p 0 + h.2.1 * p 1 + h.2.2.1 * p 2 ≤ h.2.2.2}

theorem convex_C : Convex ℝ C := by
  intro p hp q hq a b ha hb hab h hh
  have h₁ := hp h hh
  have h₂ := hq h hh
  have hd : (h.2.2.2 : ℝ) = a * h.2.2.2 + b * h.2.2.2 := by rw [← add_mul, hab, one_mul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

/-- Integer points as triples. -/
abbrev Z3 := ℤ × ℤ × ℤ

/-- The integer point of `ℝ³` with the given coordinates. -/
def toPoint (z : Z3) : Point 3 := ![z.1, z.2.1, z.2.2]

/-- Membership in `C` of an integer point, as a decidable integer check. -/
def memZ (z : Z3) : Bool :=
  halfspaces.all fun h => decide (h.1 * z.1 + h.2.1 * z.2.1 + h.2.2.1 * z.2.2 ≤ h.2.2.2)

theorem toPoint_mem_C_iff (z : Z3) : toPoint z ∈ C ↔ memZ z = true := by
  simp only [C, memZ, Set.mem_ofPred_eq, List.all_eq_true, decide_eq_true_eq]
  refine forall₂_congr fun h _ => ?_
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  rfl

theorem toPoint_add (z w : Z3) : toPoint (z + w) = toPoint z + toPoint w := by
  ext k; fin_cases k <;> simp [toPoint]

/-- The first family of the grid: `0` and `1000 e₀`. -/
def u : Fin 2 → Z3 := ![(0, 0, 0), (1000, 0, 0)]

/-- The second family of the grid: `0`, `1000 e₁` and `1000 e₂`. -/
def v : Fin 3 → Z3 := ![(0, 0, 0), (0, 1000, 0), (0, 0, 1000)]

/-- The bitmask of a subset of the grid; the point `(i, j)` has bit `3 i + j`. -/
def code (S : Finset (Fin 2 × Fin 3)) : ℕ :=
  ∑ p ∈ S, 2 ^ (3 * p.1.val + p.2.val)

/-- The integer translate cutting out `S`. -/
def yZ (S : Finset (Fin 2 × Fin 3)) : Z3 := translates.getD (code S) 0

/-- The whole certificate: `yZ S + u i + v j ∈ C` exactly when `(i, j) ∈ S`. -/
theorem certificate :
    ∀ S : Finset (Fin 2 × Fin 3), ∀ i j, memZ (yZ S + u i + v j) = decide ((i, j) ∈ S) := by
  decide +kernel

/-- Translates of the convex polytope `C ⊆ ℝ³` shatter the `2 × 3` additive grid
`{0, 1000 e₀} + {0, 1000 e₁, 1000 e₂}`. -/
theorem exists_convex_shatters_two_three :
    ∃ C : Set (Point 3), Convex ℝ C ∧ ∃ (x₀ : Fin 2 → Point 3) (x₁ : Fin 3 → Point 3)
      (y : Set (Fin 2 × Fin 3) → Point 3), ∀ i j s, y s + x₀ i + x₁ j ∈ C ↔ (i, j) ∈ s := by
  classical
  refine ⟨C, convex_C, fun i => toPoint (u i), fun j => toPoint (v j),
    fun s => toPoint (yZ s.toFinset), fun i j s => ?_⟩
  rw [← toPoint_add, ← toPoint_add, toPoint_mem_C_iff, certificate, decide_eq_true_eq,
    Set.mem_toFinset]

end VCNDimConvex.Regression.ShatterTwoByThree
