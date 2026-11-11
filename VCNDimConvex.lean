module

public import VCNDimConvex.BoundGeneral
public import VCNDimConvex.FCStatement
public import VCNDimConvex.InfiniteDim
public import VCNDimConvex.SideThree
public import VCNDimConvex.LowDim

/-!
# A finite additive VC_n bound for convex sets

This file imports the local proof. The theorem below repeats the complete binders
and conclusion of the Formal Conjectures target
`VCNDimConvex.exists_hasAddVCNDimAtMost_n_of_convex_rn_add_one` and
discharges it using the explicit bound `2^(2^(n+1)+2) - 1` from `VCNDimConvex.BoundGeneral`. It also
records the much smaller witnesses `3` for `n = 1` (`VCNDimConvex.BoundOne`) and `123` for `n = 2`
(`VCNDimConvex.Bound123`), a convex set in `ℝⁿ⁺²` of infinite VCₙ dimension
(`VCNDimConvex.InfiniteDim`), and the bound `2` in `ℝⁿ` (`VCNDimConvex.SideThree`).
-/

public section

namespace VCNDimConvex

/-- The exact uniform finite-bound existence target registered in Formal Conjectures. -/
theorem vcdim_convex_uniform_bound_solved (n : ℕ) (hn : 1 ≤ n) :
    ∃ d : ℕ, ∀ C : Set (Fin (n + 1) → ℝ), Convex ℝ C → HasAddVCNDimAtMost C n d :=
  VCNDimConvex.fc_exists_hasAddVCNDimAtMost_n_of_convex_rn_add_one n hn

/-- Every convex set in `ℝ²` has additive VC dimension at most `3`. -/
theorem vcdim_convex_one_le_three :
    ∀ C : Set (Fin 2 → ℝ), Convex ℝ C → HasAddVCDimLE 3 C :=
  VCNDimConvex.explicit_bound_one

/-- Every convex set in `ℝ³` has additive VC₂ dimension at most `123`. -/
theorem vcdim_convex_two_le_123 :
    ∀ C : Set (Fin 3 → ℝ), Convex ℝ C → HasAddVCNDimAtMost C 2 123 :=
  VCNDimConvex.explicit_bound_123

/-- Every convex set in `ℝ^(n+1)` has additive VCₙ dimension at most `2^(2^(n+1)+2) - 1`. -/
theorem vcdim_convex_le_general (n : ℕ) (hn : n ≠ 0) :
    ∀ C : Set (Fin (n + 1) → ℝ), Convex ℝ C → HasAddVCNDimAtMost C n (2 ^ (2 ^ (n + 1) + 2) - 1) :=
  VCNDimConvex.explicit_bound_general n hn

/-- There exists a convex set in `ℝⁿ⁺²` of infinite `VCₙ` dimension. -/
theorem exists_convex_rn_add_two_forall_not_hasAddVCNDimAtMost (n : ℕ) :
    ∃ C : Set (Fin (n + 2) → ℝ), Convex ℝ C ∧ ∀ d, ¬ HasAddVCNDimAtMost C n d :=
  VCNDimConvex.exists_convex_forall_not_hasAddVCNDimAtMost n

/-- Every convex set in `ℝⁿ` has additive VCₙ dimension at most `2`. -/
theorem vcdim_convex_rn_le_two (n : ℕ) (hn : 1 ≤ n) :
    ∀ C : Set (Fin n → ℝ), Convex ℝ C → HasAddVCNDimAtMost C n 2 :=
  fun C hC => VCNDimConvex.hasAddVCNDimAtMost_two_of_convex hn C hC

/-- The bound `2` in `ℝⁿ` is attained for `n = 1`, by the unit interval. -/
theorem exists_convex_r1_not_hasAddVCNDimAtMost_one :
    ∃ C : Set (Fin 1 → ℝ), Convex ℝ C ∧ ¬ HasAddVCNDimAtMost C 1 1 :=
  ⟨_, VCNDimConvex.convex_unitInterval1, VCNDimConvex.not_hasAddVCNDimAtMost_unitInterval1⟩

/-- Every convex set in `ℝ²` has additive VC₂ dimension at most `1`. -/
theorem vcdim_convex_r2_le_one :
    ∀ C : Set (Fin 2 → ℝ), Convex ℝ C → HasAddVCNDimAtMost C 2 1 :=
  VCNDimConvex.hasAddVCNDimAtMost_two_one_of_convex

end VCNDimConvex

#print axioms VCNDimConvex.vcdim_convex_rn_le_two
#print axioms VCNDimConvex.exists_convex_r1_not_hasAddVCNDimAtMost_one
#print axioms VCNDimConvex.vcdim_convex_r2_le_one
