/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.Spectral.SpecializationChain
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Finite

/-!
# Krull dimension and specialization chains

The dimension argument in Kelly, Saito and Tamme, *On pro-cdh descent on derived schemes*,
Lemma 6.6, uses the fact that normalized sections are supported on nondegenerate chains.
The geometric input is that there are no such chains above the Krull dimension.
The chains run from generic to special, in the opposite direction to inclusion of closures.

* `TauCeti.topologicalKrullDim_eq_krullDim_specialization` identifies the dimension of a
  quasi-sober space with that of its specialization preorder, as in Scholze,
  *Étale cohomology of diamonds*, Definition 21.1(i) for locally spectral spaces.
* `TauCeti.specializationChainSpace.hasDimensionLE_of_topologicalKrullDim_le` gives the
  simplicial dimension bound on any T₀ space.
* `TauCeti.specializationChainSpace.hasDimensionLT_iff` shows that the bound is sharp
  for sober spaces, including the empty space.
-/

public section

open CategoryTheory

namespace TauCeti

variable (X : Type*) [TopologicalSpace X]

/-- On a quasi-sober space, the specialization preorder computes the Krull dimension.
Indistinguishable points do not contribute strict steps. -/
theorem topologicalKrullDim_eq_krullDim_specialization [QuasiSober X] :
    topologicalKrullDim X = Order.krullDim (Specialization X) := by
  -- The preorder on the type synonym is the specialization preorder used for coheight.
  exact (topologicalKrullDim_eq_iSup_coheight X).trans
    (Order.krullDim_eq_iSup_coheight (α := Specialization X)).symm

namespace specializationChainSpace

variable [T0Space X]

variable {X} in
/-- Above a finite Krull dimension bound every specialization chain is degenerate.
This direction does not require the existence of generic points. -/
theorem hasDimensionLE_of_topologicalKrullDim_le {d : ℕ} (h : topologicalKrullDim X ≤ d) :
    SSet.HasDimensionLE (specializationChainSpace X ⋙ forget TopCat) d := by
  rw [SSet.HasDimensionLE, SSet.hasDimensionLT_iff_of_iso (forgetIsoNerve X),
    PartialOrder.hasDimensionLT_nerve_iff, Order.krullDim_orderDual, Nat.cast_succ]
  -- The closure bound uses the same preorder on X as on Specialization X.
  exact ENat.WithBot.lt_add_one_iff.mpr ((krullDim_le_topologicalKrullDim X).trans h)

/-- On a sober space the simplicial dimension and the topological Krull dimension have
the same strict natural bounds. In particular, bound zero detects the empty space. -/
theorem hasDimensionLT_iff [QuasiSober X] (d : ℕ) :
    SSet.HasDimensionLT (specializationChainSpace X ⋙ forget TopCat) d ↔
      topologicalKrullDim X < d := by
  rw [SSet.hasDimensionLT_iff_of_iso (forgetIsoNerve X), PartialOrder.hasDimensionLT_nerve_iff,
    Order.krullDim_orderDual, topologicalKrullDim_eq_krullDim_specialization]

end specializationChainSpace

end TauCeti
