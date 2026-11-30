module

public import VCNDimConvex.HullEncoding
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tools for bounding convexly independent sets of indices

A Cauchy–Schwarz double count for families of finsets with small pairwise intersections, and the
exposing-functional lemmas used by the fibre induction of `ConvexIndependentGeneral`: every point
of a convexly independent family is strictly exposed, two functionals of opposite signs on a vector
combine into one annihilating it, the functionals annihilating a subspace of codimension at most
one are proportional, and multiples of one functional strictly expose at most two of three points.
-/

@[expose] public section

namespace VCNDimConvex

open Finset Module

/-! ### Double counting -/

/-- If the members of a family of finsets pairwise meet in at most `K` elements, then the square of
their total size is controlled by Cauchy–Schwarz. -/
theorem sum_card_sq_le_of_card_inter_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (F : ι → Finset α) (K : ℕ)
    (hK : ∀ i j, i ≠ j → (F i ∩ F j).card ≤ K) :
    (∑ i, (F i).card) ^ 2 ≤
      Fintype.card α * (∑ i, (F i).card + Fintype.card ι * (Fintype.card ι - 1) * K) := by
  let d : α → ℕ := fun a => (univ.filter fun i => a ∈ F i).card
  have hcard (s : Finset α) : s.card = ∑ a, if a ∈ s then 1 else 0 := by
    simp
  have hd (a : α) : d a = ∑ i, if a ∈ F i then 1 else 0 := by
    simp [d, Finset.sum_boole]
  have hsum : ∑ a, d a = ∑ i, (F i).card := by
    simp_rw [hd, hcard]
    exact Finset.sum_comm
  have hsq : ∑ a, d a ^ 2 = ∑ i, ∑ j, (F i ∩ F j).card := by
    simp_rw [hd, sq, Finset.sum_mul_sum, hcard, Finset.mem_inter, ite_and, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hpair : ∑ i, ∑ j, (F i ∩ F j).card ≤
      ∑ i, (F i).card + Fintype.card ι * (Fintype.card ι - 1) * K := by
    have hrow (i : ι) :
        ∑ j, (F i ∩ F j).card ≤ (F i).card + (Fintype.card ι - 1) * K := by
      rw [← Finset.add_sum_erase _ _ (mem_univ i), Finset.inter_self]
      gcongr
      calc
        _ ≤ ∑ _j ∈ univ.erase i, K :=
          Finset.sum_le_sum fun j hj => hK i j (Finset.ne_of_mem_erase hj).symm
        _ = _ := by simp [Finset.card_erase_of_mem]
    calc
      _ ≤ ∑ i, ((F i).card + (Fintype.card ι - 1) * K) := Finset.sum_le_sum fun i _ => hrow i
      _ = _ := by simp [Finset.sum_add_distrib, mul_assoc]
  calc
    (∑ i, (F i).card) ^ 2 = (∑ a, d a) ^ 2 := by rw [hsum]
    _ ≤ Fintype.card α * ∑ a, d a ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := d)
    _ ≤ _ := by rw [hsq]; gcongr

/-! ### Exposing functionals -/

/-- **L0**: every point of a convexly independent family is strictly exposed. -/
theorem exists_exposing_of_convexIndependentOn {ι : Type*} [DecidableEq ι] {D : ℕ}
    {q : ι → Point D} {V : Finset ι} (hV : ConvexIndependentOn q V) {i : ι} (hi : i ∈ V) :
    ∃ ν : Dual ℝ (Point D), ∀ j ∈ V.erase i, ν (q j) < ν (q i) := by
  have hfin : (q '' ((V.erase i : Finset ι) : Set ι)).Finite :=
    (V.erase i).finite_toSet.image q
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (hfin.isCompact_convexHull ℝ).isClosed (hV i hi)
  exact ⟨f.toLinearMap, fun j hj =>
    (hf _ (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)).trans hu⟩

/-- Two functionals of opposite signs on `w` combine into one annihilating `w`, preserving every
strict inequality they share and every vector they both annihilate. -/
theorem exists_combination_annihilating {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ν ν' : Dual ℝ E) (w : E) (h : ν w < 0) (h' : 0 < ν' w) :
    ∃ ν₀ : Dual ℝ E, ν₀ w = 0 ∧ (∀ x y, ν x < ν y → ν' x < ν' y → ν₀ x < ν₀ y) ∧
      ∀ v, ν v = 0 → ν' v = 0 → ν₀ v = 0 := by
  refine ⟨ν' w • ν - ν w • ν', by simp [mul_comm], fun x y hxy hxy' => ?_,
    fun v hv hv' => by simp [hv, hv']⟩
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  nlinarith

/-- The functionals annihilating a subspace of codimension at most one are all proportional. -/
theorem exists_forall_eq_smul_of_finrank {D : ℕ} (W : Submodule ℝ (Point D))
    (hW : D ≤ finrank ℝ W + 1) :
    ∃ φ : Dual ℝ (Point D), ∀ ν : Dual ℝ (Point D), (∀ w ∈ W, ν w = 0) → ∃ c : ℝ, ν = c • φ := by
  have hann : finrank ℝ W.dualAnnihilator ≤ 1 := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    simp only [Module.finrank_fin_fun] at this
    omega
  have : Module.Free ℝ W.dualAnnihilator := Module.Free.of_divisionRing ℝ W.dualAnnihilator
  obtain ⟨φ, hφ⟩ := (finrank_le_one_iff (K := ℝ) (V := W.dualAnnihilator)).mp hann
  refine ⟨φ, fun ν hν => ?_⟩
  obtain ⟨c, hc⟩ := hφ ⟨ν, (Submodule.mem_dualAnnihilator ν).mpr hν⟩
  exact ⟨c, by simpa using congrArg Subtype.val hc.symm⟩

/-- Multiples of a single functional strictly expose at most two of three points. -/
theorem not_three_exposed_of_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (φ : Dual ℝ E)
    (b : Fin 3 → E) (c : Fin 3 → ℝ) (hc : ∀ k l, l ≠ k → c k * φ (b l) < c k * φ (b k)) :
    False := by
  have hne (k : Fin 3) : c k ≠ 0 := by
    rintro h0
    have := hc k (k + 1) (by fin_cases k <;> decide)
    simp [h0] at this
  -- Two of the three coefficients have the same sign, which gives opposite strict inequalities.
  have key (k l : Fin 3) (hkl : k ≠ l) (hpos : 0 < c k * c l) : False := by
    have h1 := hc k l hkl.symm
    have h2 := hc l k hkl
    have h3 : 0 < c k * (φ (b k) - φ (b l)) := by linarith
    have h4 : 0 < c l * (φ (b l) - φ (b k)) := by linarith
    nlinarith [mul_pos h3 h4, mul_nonneg hpos.le (sq_nonneg (φ (b k) - φ (b l)))]
  rcases (hne 0).lt_or_gt with h0 | h0 <;> rcases (hne 1).lt_or_gt with h1 | h1 <;>
    rcases (hne 2).lt_or_gt with h2 | h2
  all_goals first
    | exact key 0 1 (by decide) (by nlinarith)
    | exact key 0 2 (by decide) (by nlinarith)
    | exact key 1 2 (by decide) (by nlinarith)

end VCNDimConvex
