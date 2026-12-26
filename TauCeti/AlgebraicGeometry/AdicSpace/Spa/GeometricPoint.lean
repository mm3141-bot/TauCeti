/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.CompletedAlgClosure
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.FieldExtension
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic

/-!
# Field neighbourhoods of the adic geometric point

For a separable extension `L/K`, the lifts of the geometric point to `Spa(L, L°)`
correspond to embeddings of `L` into the separable closure. Precomposing a lift with
the adic automorphism of a Galois element postcomposes the embedding with that element.
This fixes the direction of the Galois action on pointed étale neighbourhoods,
as in the stalk convention of the Stacks Project, Tag 03QW.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.AdicSpace

namespace TauCeti.CompletedAlgClosure

universe u

variable (K L : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [NormedAlgebra K L] [Algebra.IsSeparable K L]

/-- The geometric point is the structure map for the completed algebraic closure. -/
theorem adicPoint_eq_normedFieldMap :
    adicPoint K = normedFieldMap K (CompletedAlgClosure K) := by
  apply (ofPairHomEquiv _ _).injective
  apply Huber.Pair.Hom.ext
  simp

private def pointIso :
    Over.mk (adicPoint K) ≅ Over.mk (normedFieldMap K (CompletedAlgClosure K)) :=
  Over.isoMk (Iso.refl _) (by simp [adicPoint_eq_normedFieldMap])

/-- Embeddings in the separable closure give exactly the lifts of the geometric point.
The comparison through the spectral algebraic closure uses Mathlib's
`Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits` twice. -/
def adicPointHomEquiv :
    (Over.mk (adicPoint K) ⟶ Over.mk (normedFieldMap K L)) ≃ (L →ₐ[K] SeparableClosure K) :=
  let a : (L →ₐ[K] SeparableClosure K) ≃ (L →ₐ[K] AlgebraicClosure K) :=
    Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits _ _ fun x ↦
      IsSepClosed.splits_codomain _ (Algebra.IsSeparable.isSeparable K x)
  let b : (L →ₐ[K] AlgebraicClosure K) ≃ (L →ₐ[K] SpectralAlgClosure K) :=
    (AlgEquiv.refl (R := K) (A₁ := L)).arrowCongr (SpectralAlgClosure.algEquiv K)
  let c : (L →ₐ[K] SpectralAlgClosure K) ≃ (L →ₐ[K] CompletedAlgClosure K) :=
    Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits _ _ fun _ ↦ IsAlgClosed.splits _
  ((pointIso K).homCongr (Iso.refl _)).trans ((normedFieldHomEquiv K L _).trans
    ((a.trans b).trans c).symm)

variable {K L}

/-- The ring map of the lift sends each element to its embedded value in the completion. -/
@[simp]
theorem adicPointHomEquiv_symm_apply (i : L →ₐ[K] SeparableClosure K) (x : L) :
    (ofPairHomEquiv _ _ ((adicPointHomEquiv K L).symm i).left).toRingHom x =
      (SpectralAlgClosure.algEquiv K (i x) : CompletedAlgClosure K) := by
  simp [adicPointHomEquiv, pointIso, Iso.homCongr,
    Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits_apply_apply,
    UniformSpace.Completion.algebraMap_def]

/-- Evaluation of the embedding associated to a lift, viewed in the completion. -/
@[simp]
theorem adicPointHomEquiv_apply (v : Over.mk (adicPoint K) ⟶ Over.mk (normedFieldMap K L))
    (x : L) :
    (SpectralAlgClosure.algEquiv K (adicPointHomEquiv K L v x) : CompletedAlgClosure K) =
      (ofPairHomEquiv _ _ v.left).toRingHom x := by
  rw [← adicPointHomEquiv_symm_apply, Equiv.symm_apply_apply]

/-- Precomposing a point by the adic map of `σ` postcomposes its embedding by `σ`. -/
@[simp]
theorem adicPointHomEquiv_adicPointAutMulEquiv_comp (σ : Field.absoluteGaloisGroup K)
    (v : Over.mk (adicPoint K) ⟶ Over.mk (normedFieldMap K L)) :
    adicPointHomEquiv K L ((adicPointAutMulEquiv K σ).unop.asIso.hom ≫ v) =
      (absoluteGaloisGroupRestrictEquiv K σ).toAlgHom.comp (adicPointHomEquiv K L v) := by
  apply AlgHom.ext
  intro x
  apply Subtype.ext
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  refine Eq.trans ?_ (coe_absoluteGaloisGroupRestrictEquiv_apply K σ _).symm
  apply (SpectralAlgClosure.algEquiv K).injective
  apply UniformSpace.Completion.coe_injective
  rw [adicPointHomEquiv_apply]
  let τ : Gal(AlgebraicClosure K/K) := σ
  have act (y : SeparableClosure K) :
      σ.toContinuousAlgEquiv (SpectralAlgClosure.algEquiv K y) =
        (SpectralAlgClosure.algEquiv K (τ y) :
          CompletedAlgClosure K) := by
    rw [Field.absoluteGaloisGroup.toContinuousAlgEquiv_coe,
      SpectralAlgClosure.absoluteGaloisGroupEquiv_apply, AlgEquiv.symm_apply_apply]
    -- The absolute Galois group wraps the algebra equivalence. Its underlying algebra
    -- homomorphism and the equivalence have the same function by definition.
    rfl
  rw [← act, adicPointHomEquiv_apply]
  simp

variable {E : Type u} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
  [NormedAlgebra K E] [Algebra.IsSeparable K E]

/-- Passing along a map of field neighbourhoods restricts the embedding. -/
@[simp]
theorem adicPointHomEquiv_comp
    (v : Over.mk (adicPoint K) ⟶ Over.mk (normedFieldMap K E))
    (f : Over.mk (normedFieldMap K E) ⟶ Over.mk (normedFieldMap K L)) :
    adicPointHomEquiv K L (v ≫ f) =
      (adicPointHomEquiv K E v).comp (normedFieldHomEquiv K L E f) := by
  apply AlgHom.ext
  intro x
  apply Subtype.ext
  apply (SpectralAlgClosure.algEquiv K).injective
  apply UniformSpace.Completion.coe_injective
  rw [AlgHom.comp_apply, adicPointHomEquiv_apply, adicPointHomEquiv_apply]
  simp

/-- Two maps of field neighbourhoods that preserve the same pointing are equal. -/
theorem cancel_adicPointHom (v : Over.mk (adicPoint K) ⟶ Over.mk (normedFieldMap K E))
    {f g : Over.mk (normedFieldMap K E) ⟶ Over.mk (normedFieldMap K L)} :
    v ≫ f = v ≫ g ↔ f = g := by
  rw [← (adicPointHomEquiv K L).injective.eq_iff, adicPointHomEquiv_comp,
    adicPointHomEquiv_comp, AlgHom.cancel_left (adicPointHomEquiv K E v).injective,
    (normedFieldHomEquiv K L E).injective.eq_iff]

/-- Pointed morphisms between separable field neighbourhoods are indexed by reverse
inclusion of the corresponding subfields of the separable closure. -/
theorem existsUnique_comp_eq_iff_fieldRange_le
    (v : Over.mk (adicPoint K) ⟶ Over.mk (normedFieldMap K E))
    (w : Over.mk (adicPoint K) ⟶ Over.mk (normedFieldMap K L)) :
    (∃! f : Over.mk (normedFieldMap K E) ⟶ Over.mk (normedFieldMap K L), v ≫ f = w) ↔
      (adicPointHomEquiv K L w).fieldRange ≤ (adicPointHomEquiv K E v).fieldRange := by
  have transfer := AdicSpace.existsUnique_comp_eq_iff_fieldRange_le
    ((pointIso K).inv ≫ v) ((pointIso K).inv ≫ w)
  simp only [Category.assoc, cancel_epi] at transfer
  rw [transfer]
  let i : SeparableClosure K →ₐ[K] CompletedAlgClosure K :=
    (IsScalarTower.toAlgHom K (SpectralAlgClosure K) (CompletedAlgClosure K)).comp
      ((SpectralAlgClosure.algEquiv K).toAlgHom.comp
        (separableClosure K (AlgebraicClosure K)).val)
  have compare {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
      [NormedAlgebra K F] [Algebra.IsSeparable K F]
      (p : Over.mk (adicPoint K) ⟶ Over.mk (normedFieldMap K F)) :
      normedFieldHomEquiv K F _ ((pointIso K).inv ≫ p) = i.comp (adicPointHomEquiv K F p) := by
    ext x
    simp [i, pointIso, UniformSpace.Completion.algebraMap_def]
  rw [compare, compare, ← AlgHom.map_fieldRange, ← AlgHom.map_fieldRange,
    IntermediateField.map_le_map_iff]

end TauCeti.CompletedAlgClosure
