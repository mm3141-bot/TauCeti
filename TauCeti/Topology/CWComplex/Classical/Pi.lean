/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
import TauCeti.Topology.CWComplex.Classical.Product
import TauCeti.Topology.CWComplex.Classical.Image

/-!
# CW structures on finite dependent products

For applications to pointed comparisons on tori one needs a CW structure on the product
itself. Following the finite induction of `TauCeti.FiniteCWType.pi`, we transport the product
cells of `TauCeti.cwComplexProdOfLocallyCompactSpace` (Hatcher, *Algebraic Topology*,
Theorem A.6) along the homeomorphisms which reindex the factors.
-/

public section

open Set Topology

universe u v

namespace TauCeti

/-- A finite product of locally compact Hausdorff CW complexes admits a CW structure
in the product topology. -/
theorem nonempty_cwComplex_pi {ι : Type v} [Finite ι] (X : ι → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] [∀ i, LocallyCompactSpace (X i)]
    [∀ i, CWComplex (univ : Set (X i))] :
    Nonempty (CWComplex (univ : Set (∀ i, X i))) := by
  have transport {A B : Type (max u v)} [TopologicalSpace A] [TopologicalSpace B]
      (e : A ≃ₜ B) [CWComplex (univ : Set A)] : Nonempty (CWComplex (univ : Set B)) := by
    let := e.isClosedEmbedding.relCWComplex (C := (univ : Set A)) (D := ∅)
      (C' := univ) (D' := ∅) (image_univ_of_surjective e.surjective) (image_empty _)
    exact ⟨RelCWComplex.toCWComplex univ⟩
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨_⟩ := ih (fun i ↦ X (e i))
    exact transport (Homeomorph.piCongrLeft (Y := X) e)
  | h_empty => exact ⟨inferInstance⟩
  | @h_option α _ ih =>
    obtain ⟨_⟩ := ih (fun i ↦ X (some i))
    have : LocallyCompactSpace (univ : Set (∀ i : α, X (some i))) :=
      isClosed_univ.locallyCompactSpace
    have h := cwComplexProdOfLocallyCompactSpace (C := (univ : Set (X none)))
      (D := (univ : Set (∀ i : α, X (some i))))
    rw [univ_prod_univ] at h
    exact transport (piOptionEquivProdHomeomorph X).symm

end TauCeti
