/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Substack
import TauCeti.AlgebraicGeometry.Stack.Monomorphism.FieldValuedPoint

/-!
# Supports of substacks

The support of a substack is the image of its inclusion on field-valued points
(Stacks Project, Definition 100.4.2). This forgets scheme structure, so different
closed substacks can have the same support.

For arbitrary substacks, membership can be tested after extending the field of a
representative. For inclusions representable by algebraic spaces, in particular for
locally closed substacks, the original field suffices. Supports
commute with inverse images, and a factorization through a substack is surjective
on points exactly when the substack has the prescribed image as support.
-/

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.Substack

open _root_.AlgebraicGeometry SchPseudofunctor

universe u

variable {X Y : StackInGroupoids.{u}} (Z : Substack X)

/-- The subset of points of the ambient stack represented by objects of the substack. -/
noncomputable def support : Set X.toSchPseudofunctor.pointSet :=
  Set.range (pointSetMap Z.ι)

/-- The support is the image of the inclusion on points. -/
theorem support_def : Z.support = Set.range (pointSetMap Z.ι) := (rfl)

/-- A field-valued object represents a point of the support exactly when it belongs
to the substack after some field extension. -/
theorem toPoint_mem_support_iff (x : X.toSchPseudofunctor.FieldValuedObject) :
    x.toPoint ∈ Z.support ↔
      ∃ (L : Type u) (_ : Field L) (i : x.K →+* L), Z.prop _ (x.restrict i) := by
  rw [support_def]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨y, rfl⟩ := FieldValuedObject.toPoint_surjective _ p
    rw [pointSetMap_toPoint, FieldValuedObject.toPoint_eq_iff,
      FieldValuedObject.related_iff] at hp
    obtain ⟨L, _, i, j, ⟨e⟩⟩ := hp
    have hy := (Z.essImage_ι_app_iff (y.map Z.ι).obj).mp ⟨y.obj, ⟨Iso.refl _⟩⟩
    exact ⟨L, inferInstance, j, (Z.prop _).prop_of_iso e
      (Z.map_obj hy (Spec.map (CommRingCat.ofHom i)).op.toLoc)⟩
  · rintro ⟨L, _, i, hi⟩
    rw [← x.pointOfObject_moduliClass_restrict i, pointOfObject_moduliClass]
    exact toPoint_mem_range_pointSetMap_of_essImage Z.ι _ ((Z.essImage_ι_app_iff _).mpr hi)

/-- If the inclusion is representable by algebraic spaces, membership is detected
over the original field. This applies in particular to locally closed substacks. -/
theorem toPoint_mem_support_iff_of_isRepresentableBySpaces (h : IsRepresentableBySpaces Z.ι)
    (x : X.toSchPseudofunctor.FieldValuedObject) :
    x.toPoint ∈ Z.support ↔ Z.prop _ x.obj := by
  have hm := (StackInGroupoids.Hom.isMonomorphism_iff Z.ι).mpr
    ⟨h, Z.isFiberwiseFullyFaithful_ι⟩
  rw [support_def, hm.toPoint_mem_range_pointSetMap_iff, essImage_ι_app_iff]

/-- Inclusion of substacks implies inclusion of their supports. -/
theorem support_mono : Monotone (support (X := X)) := by
  intro V W h p
  induction p using pointSetInductionOn with
  | _ x =>
    rw [toPoint_mem_support_iff, toPoint_mem_support_iff]
    rintro ⟨L, _, i, hi⟩
    exact ⟨L, inferInstance, i, le_iff.mp h _ hi⟩

@[simp]
theorem support_top : (⊤ : Substack X).support = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  induction p using pointSetInductionOn with
  | _ x =>
    rw [toPoint_mem_support_iff]
    exact ⟨x.K, inferInstance, RingHom.id _, top_prop _⟩

/-- Support commutes with arbitrary base change. -/
@[simp]
theorem support_comap (f : Y.Hom X) :
    (Z.comap f).support = pointSetMap f ⁻¹' Z.support := by
  ext p
  induction p using pointSetInductionOn with
  | _ y =>
    rw [Set.mem_preimage, pointSetMap_toPoint, toPoint_mem_support_iff, toPoint_mem_support_iff]
    refine exists_congr fun L ↦ exists_congr fun _ ↦ exists_congr fun i ↦ ?_
    rw [comap_prop_iff]
    exact (Z.prop _).prop_iff_of_iso (f.naturalityObjIso (Spec.map (CommRingCat.ofHom i)).op.toLoc
      y.obj)

/-- A factorization through a substack is surjective on points precisely when
the image of the original morphism is the support of the substack. -/
theorem surjective_pointSetMap_iff_of_comp_ι_iso {S : SchPseudofunctor.{u}}
    {f : S ⟶ X.toSchPseudofunctor} {g : S ⟶ Z.toStack.toSchPseudofunctor}
    (e : g ≫ Z.ι ≅ f) :
    Function.Surjective (pointSetMap g) ↔ Set.range (pointSetMap f) = Z.support := by
  rw [← pointSetMap_eq_of_iso e, pointSetMap_comp, Set.range_comp, support_def,
    ← Set.range_eq_univ]
  exact ⟨fun h ↦ by rw [h, Set.image_univ], fun h ↦
    Z.isFiberwiseFullyFaithful_ι.pointSetMap_injective.image_injective
      (h.trans (Set.image_univ.symm))⟩

/-- The support of the range substack is the image on points. -/
@[simp]
theorem support_range (f : Y.Hom X) (hf : f.IsFiberwiseFullyFaithful) :
    (range f hf).support = Set.range (pointSetMap f) := by
  apply Eq.symm
  apply ((range f hf).surjective_pointSetMap_iff_of_comp_ι_iso (toRangeCompιIso f hf)).mp
  obtain ⟨g, _, _, ⟨e⟩⟩ := (isFiberwiseEquiv_toRange f hf).exists_inv
  have he := pointSetMap_eq_of_iso e
  rw [pointSetMap_comp, pointSetMap_id] at he
  exact Function.RightInverse.surjective (g := pointSetMap g) (congrFun he)

/-- For a morphism restricted to a substack, the image of its support is precisely
the support of a proposed image substack iff the induced map is surjective on points. -/
theorem image_support_eq_iff_of_comp_ι_iso (V : Substack Y)
    (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {g : V.toStack.toSchPseudofunctor ⟶ Z.toStack.toSchPseudofunctor}
    (e : g ≫ Z.ι ≅ V.ι ≫ f) :
    pointSetMap f '' V.support = Z.support ↔ Function.Surjective (pointSetMap g) := by
  rw [Z.surjective_pointSetMap_iff_of_comp_ι_iso e, pointSetMap_comp, Set.range_comp,
    V.support_def]

end TauCeti.AlgebraicGeometry.Substack
