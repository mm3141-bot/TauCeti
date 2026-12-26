/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.Analytic
public import TauCeti.NumberTheory.Padics.Distribution.MvAnalyticStage.Transition
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Common analytic levels for families of weights

To find a common analytic level it suffices to control the values of the weights on
finitely many topological generators of the principal units. We use the depth convention
of Andreatta–Iovita–Pilloni, *The adic, cuspidal, Hilbert eigenvarieties*, Proposition 2.8.

* `principalCharacterRadius_lt_iff_of_generators` tests a strict radius bound on a finite
  generating family. Compactness of the group allows positive words alone to be used.
* `exists_forall_principalCharacterRadius_lt_amiceRadius` gives a single level on a compact
  parameter space. Only the distances from one at the chosen generators need vary continuously.
* `exists_forall_eval_transitionLE_eq_apply_padicPowProdHomeomorph` gives norm-one expansions
  at that level in every deep principal unit chart, compatible with refinement of the level.
  The expansions are pointwise in the parameter. No rigid structure on the parameter is assumed.
-/

public section

open Filter

namespace TauCeti.NumberField.PadicIntegralAlgebra

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  {ι : Type*} {u : ι → principalUnits K p (principalCharacterDepth p)}

section Radius

variable {R : Type*} [SeminormedRing R] [IsUltrametricDist R]

/-- A closed bound in the unit interval on a topologically generating family controls the
principal radius, even for an infinite family. -/
theorem principalCharacterRadius_le_iff_of_generators
    (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤)
    {κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ} {B : ℝ} (hB : 0 ≤ B) (hB' : B ≤ 1) :
    principalCharacterRadius κ ≤ B ↔ ∀ i, ‖(κ (u i) : R) - 1‖ ≤ B := by
  refine ⟨fun h i ↦ (norm_sub_one_le_principalCharacterRadius κ (u i).property).trans h,
    fun h ↦ principalCharacterRadius_le_iff.mpr fun x hx ↦ ?_⟩
  let f : principalUnits K p (principalCharacterDepth p) → R := fun v ↦ κ v
  have hf : Continuous f :=
    Units.continuous_val.comp (κ.continuous.comp continuous_subtypeVal)
  have hd := dense_submonoidClosure_iff_subgroupClosure.mpr
    (Subgroup.dense_iff_topologicalClosure_eq_top.mpr hu)
  have hclosed : IsClosed {v | ‖f v - 1‖ ≤ B} :=
    isClosed_le (hf.sub continuous_const).norm continuous_const
  suffices (Submonoid.closure (Set.range u) : Set _) ⊆ {v | ‖f v - 1‖ ≤ B} from
    closure_minimal this hclosed (hd ⟨x, hx⟩)
  intro v hv
  induction hv using Submonoid.closure_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    exact h i
  | one => simpa [f] using hB
  | mul a b _ _ ha hb =>
    simpa only [Set.mem_ofPred_eq, f, Subgroup.coe_mul, map_mul, Units.val_mul] using
      TauCeti.norm_mul_sub_one_le hB' (a := f a) (b := f b) ha hb

variable [Finite ι]

/-- Strict bounds can be tested on finitely many generators, including the endpoint
where the requested bound is one. -/
theorem principalCharacterRadius_lt_iff_of_generators
    (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤)
    {κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ} {B : ℝ} (hB : 0 < B) (hB' : B ≤ 1) :
    principalCharacterRadius κ < B ↔ ∀ i, ‖(κ (u i) : R) - 1‖ < B := by
  refine ⟨fun h i ↦ (norm_sub_one_le_principalCharacterRadius κ (u i).property).trans_lt h,
    fun h ↦ ?_⟩
  cases isEmpty_or_nonempty ι with
  | inl he =>
    exact ((principalCharacterRadius_le_iff_of_generators hu le_rfl
      (zero_le_one' ℝ)).mpr (fun i ↦ isEmptyElim i)).trans_lt hB
  | inr hn =>
    obtain ⟨i, hi⟩ := Finite.exists_max fun j ↦ ‖(κ (u j) : R) - 1‖
    exact ((principalCharacterRadius_le_iff_of_generators hu (norm_nonneg _)
      ((h i).le.trans hB')).mpr hi).trans_lt (h i)

/-- A compact family with continuous generator distances strictly below one has a common
Amice bound. Neither completeness nor power multiplicativity is needed for this estimate. -/
theorem exists_forall_principalCharacterRadius_lt_amiceRadius
    (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (κ : X → (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ)
    (hc : ∀ i, Continuous fun x ↦ ‖(κ x (u i) : R) - 1‖)
    (hlt : ∀ i x, ‖(κ x (u i) : R) - 1‖ < 1) :
    ∃ h, ∀ x, principalCharacterRadius (κ x) < amiceRadius p h := by
  cases isEmpty_or_nonempty X with
  | inl he => exact ⟨0, fun x ↦ isEmptyElim x⟩
  | inr hn =>
    suffices ∀ᶠ h in atTop, ∀ i x, ‖(κ x (u i) : R) - 1‖ < amiceRadius p h by
      obtain ⟨h, hh⟩ := this.exists
      exact ⟨h, fun x ↦ (principalCharacterRadius_lt_iff_of_generators hu
        (amiceRadius_pos h) (amiceRadius_lt_one h).le).mpr fun i ↦ hh i x⟩
    refine eventually_all.mpr fun i ↦ ?_
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (hc i).continuousOn
    obtain ⟨h, hh⟩ := exists_lt_amiceRadius (p := p) (hlt i x)
    exact (eventually_ge_atTop h).mono fun k hk y ↦
      (hx (Set.mem_univ y)).trans_lt (hh.trans_le (strictMono_amiceRadius.monotone hk))

end Radius

open MvAnalyticStage

/-- A compact family satisfying the finite generator test admits a common analytic level
in every principal unit chart of depth at least `principalCharacterDepth p`.
Each expansion restricts to finer levels with norm exactly one and unchanged values. -/
theorem exists_forall_eval_transitionLE_eq_apply_padicPowProdHomeomorph
    {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
    [Module ℚ_[p] R] [IsBoundedSMul ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
    [NormOneClass R]
    (S : Type*) [Semiring S] [Module S R] [ContinuousConstSMul S R] [SMulCommClass ℤ_[p] S R]
    [Finite ι] (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (κ : X → (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ)
    (hc : ∀ i, Continuous fun x ↦ ‖(κ x (u i) : R) - 1‖)
    (hlt : ∀ i x, ‖(κ x (u i) : R) - 1‖ < 1) :
    ∃ h, ∀ x, ∀ {s : ℕ} (hs : principalCharacterDepth p ≤ s)
      {v : Fin (Module.finrank ℚ K) → principalUnits K p s}
      (hv : (Subgroup.closure (Set.range v)).topologicalClosure = ⊤),
      let hs' := one_lt_sub_one_mul_of_principalCharacterDepth_le Fact.out hs
      ∃ f : MvAnalyticStage p (Fin (Module.finrank ℚ K)) h R, ∀ k (hk : h ≤ k),
        ‖transitionLE S hk f‖ = 1 ∧ ⇑(eval S (transitionLE S hk f)) =
          fun z ↦ ((κ x ((isUniform_principalUnits hs').padicPowProdHomeomorph hv
            (topologicalGeneratorRankNat_principalUnits hs').symm z) : Rˣ) : R) := by
  obtain ⟨h, hh⟩ := exists_forall_principalCharacterRadius_lt_amiceRadius hu κ hc hlt
  refine ⟨h, fun x s hs v hv ↦ ?_⟩
  obtain ⟨f, hf, he⟩ :=
    exists_eval_eq_apply_padicPowProdHomeomorph_of_principalCharacterRadius_lt S (κ x) (hh x) hs hv
  refine ⟨f, fun k hk ↦ ?_⟩
  rw [eval_transitionLE]
  refine ⟨le_antisymm ((norm_transitionLE_le S hk f).trans_eq hf) ?_, he⟩
  have hzero : eval S f 0 = 1 := by simpa using congrFun he 0
  calc
    1 = ‖eval S f 0‖ := by rw [hzero, norm_one]
    _ ≤ ‖eval S f‖ := (eval S f).norm_coe_le_norm _
    _ ≤ ‖transitionLE S hk f‖ := by
      rw [← eval_transitionLE S hk f]
      exact norm_eval_le S _

end TauCeti.NumberField.PadicIntegralAlgebra
