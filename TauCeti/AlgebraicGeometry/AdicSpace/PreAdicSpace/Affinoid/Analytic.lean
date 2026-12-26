/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyTate
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Discreteness

/-!
# Tate charts on the analytic locus of an affinoid

The analytic open subspace of a spectrum is quasi-compact. Finite generators of an ideal
of definition give an explicit cover by Tate affinoids, even over a non-Tate ring.
The results take any open immersion with image the analytic points, so they apply to both
the pre-adic and the adic analytic-locus inclusions.

We transport the rational cover of `ValuationSpectrum.spaAnalytic` and the Tate charts of
`PreAdicSpace.LocallyTate` to this open subspace. See Wedhorn, *Adic Spaces*,
arXiv:1910.05934v1, Remarks 7.40 and 7.50.
-/

public section

open CategoryTheory TopologicalSpace

namespace TauCeti.ValuationSpectrum

open Huber PreAdicSpace

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {P : PairOfDefinition A} {Aplus : Subring A}
  {hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a} {hP : P.ringOfDefinition ≤ Aplus}
  {U : PreAdicSpace.{u}} (i : U ⟶ presentationLimitPreAdicSpace P Aplus hAplus hP)
  (hi : Set.range i.base = (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticPoints)

include hi

/-- The analytic open subspace of an adic spectrum is quasi-compact. -/
theorem compactSpace_of_range_eq_analyticPoints [IsOpenImmersion i] : CompactSpace U := by
  rw [← isCompact_univ_iff, i.isOpenEmbedding.isInducing.isCompact_iff, Set.image_univ,
    hi, analyticPoints_presentationLimitPreAdicSpace]
  exact isCompact_val_preimage_spaAnalytic P Aplus

/-- For a separated ring, the analytic locus is empty exactly when the topology is discrete. -/
theorem isEmpty_iff_discreteTopology_of_range_eq_analyticPoints [T0Space A] :
    IsEmpty U ↔ DiscreteTopology A := by
  have : IsHuberRing A := ⟨⟨P⟩⟩
  have hle : Aplus ≤ powerBoundedSubring A := fun _ ha ↦ mem_powerBoundedSubring.mpr (hAplus ha)
  rw [← Set.range_eq_empty_iff (f := i.base), hi, analyticPoints_presentationLimitPreAdicSpace,
    ← spaAnalytic_eq_empty_iff_discreteTopology Aplus hle]
  -- The underlying carrier of the presentation limit is the subtype of Spa points.
  change (Subtype.val ⁻¹' spaAnalytic Aplus : Set (spa Aplus)) = ∅ ↔ _
  rw [← Set.image_eq_empty (f := (Subtype.val : spa Aplus → ValuationSpectrum A)),
    Set.image_preimage_eq_of_subset]
  rw [Subtype.range_coe]
  exact spaAnalytic_subset_spa Aplus

omit hi

variable (T : Finset A)

/-- A finite generating set of the extended ideal of definition covers any space mapping
into the analytic locus by the inverse images of the rational domains `R(T/t)`. -/
theorem iSup_map_spaBasicOpen_eq_top_of_range_subset_analyticPoints
    (hi : Set.range i.base ⊆ (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticPoints)
    (hT : Ideal.span (T : Set A) = P.extendedIdealOfDefinition) :
    (⨆ t ∈ T, (Opens.map i.base).obj (spaBasicOpen Aplus T t)) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  have hx := hi (Set.mem_range_self x)
  rw [analyticPoints_presentationLimitPreAdicSpace,
    spaAnalytic_eq_biUnion_rationalSubset_of_span_eq_extendedIdealOfDefinition P Aplus T hT] at hx
  obtain ⟨t, ht, h⟩ := Set.mem_iUnion₂.mp (Set.mem_preimage.mp hx)
  exact Opens.mem_iSup.mpr ⟨t, Opens.mem_iSup.mpr ⟨ht, mem_spaBasicOpen.mpr h⟩⟩

/-- Rational domains with topologically nilpotent denominator remain Tate affinoids on
any open subspace containing the analytic locus. This applies to every denominator in a
generating set of the ideal of definition in the ring of definition. -/
theorem map_spaBasicOpen_mem_tateAffinoidOpens_of_analyticPoints_subset_range
    [IsOpenImmersion i]
    (hi : (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticPoints ⊆ Set.range i.base)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) {s : A} (hs : IsTopologicallyNilpotent s) :
    (Opens.map i.base).obj (spaBasicOpen Aplus T s) ∈ U.tateAffinoidOpens := by
  have hV := spaBasicOpen_mem_tateAffinoidOpens_of_isTopologicallyNilpotent
    P Aplus hAplus hP hT hs
  let V : Opens (presentationLimitPreAdicSpace P Aplus hAplus hP) := spaBasicOpen Aplus T s
  have hsub : V ≤ i.isOpenEmbedding.isOpenMap.functor.obj ⊤ := by
    intro x hx
    have han := subset_analyticPoints_of_mem_tateAffinoidOpens hV hx
    obtain ⟨y, rfl⟩ := hi han
    exact ⟨y, trivial, rfl⟩
  let W := (Opens.map i.base).obj V
  have hr := IsOpenImmersion.range_ofRestrict_comp_base i W
  have him : i.isOpenEmbedding.isOpenMap.functor.obj W = V :=
    (Opens.functor_obj_map_obj _ _).trans (inf_eq_right.mpr hsub)
  rw [him] at hr
  let e := IsOpenImmersion.isoOfRangeEq _ _ hr
  exact (mem_propOpens_iff _).mpr
    ((ObjectProperty.prop_iff_of_iso isTateAffinoid e).mpr ((mem_propOpens_iff _).mp hV))

end TauCeti.ValuationSpectrum
