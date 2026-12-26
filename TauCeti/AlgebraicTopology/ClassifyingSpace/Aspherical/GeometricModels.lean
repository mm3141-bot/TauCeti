/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Aspherical.Homology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Torus
public import TauCeti.AlgebraicTopology.ClassifyingSpace.WedgeCircles
public import TauCeti.Topology.CWComplex.Classical.Pi
public import TauCeti.Topology.CWComplex.Classical.WedgeSum.Circles

/-!
# The homology comparison for tori and wedges of circles

The geometric comparisons for these spaces use homotopy equivalences with Milnor's model
that need not preserve the base point. Their specified basepoint paths identify the induced
maps on fundamental groups with the winding vectors and free generators respectively.
Thus in every degree the geometric isomorphisms agree with the pointed comparison
`TauCeti.IsAspherical.singularHomologyIsoGroupHomology` with these identifications
(see Hatcher, *Algebraic Topology*, Section 2.2 for the group homology interpretation).

Both statements work with any CW structure on the source. For the wedge,
`TauCeti.WedgeSum.circleCWComplex` is an instance. For a finite torus, install
`TauCeti.addCircleCWComplex` on each factor and use `TauCeti.nonempty_cwComplex_pi`
to obtain a structure on the product.
-/

public section

universe u

namespace TauCeti.IsAspherical

open WedgeSum

variable (k : Type u) [CommRing k] (n : ℕ)

/-- For a finite torus with the winding-number identification of its fundamental group,
the pointed homology comparison is the geometric torus comparison. -/
theorem singularHomologyIsoGroupHomology_torus {ι : Type u} [Finite ι] {p : ι → ℝ}
    [Topology.CWComplex (Set.univ : Set (∀ i, AddCircle (p i)))]
    (hp : ∀ i, p i ≠ 0) :
    (AddCircle.isAspherical_pi p 0).singularHomologyIsoGroupHomology
        (AddCircle.piFundamentalGroupMulEquivZero hp) k n =
      torusSingularHomologyIsoGroupHomology k p hp n := by
  ext1
  rw [torusSingularHomologyIsoGroupHomology_hom]
  exact (AddCircle.isAspherical_pi p 0).singularHomologyIsoGroupHomology_hom_eq_of_path _ k n
    (torusClassifyingSpaceBasepointPath p hp)
    (classifyingSpaceFundamentalGroupMulEquiv_map_torusHomotopyEquivClassifyingSpace p hp)

/-- For a wedge of circles with the free generators given by the circle loops, the pointed
homology comparison is the geometric wedge comparison, even for infinitely many circles. -/
theorem singularHomologyIsoGroupHomology_wedgeCircles (S : Type u)
    [Topology.CWComplex (Set.univ : Set (WedgeSum fun _ : S ↦ (1 : Circle)))] :
    (isEilenbergMacLaneSpaceOne_circle S).isAspherical.singularHomologyIsoGroupHomology
        (circleFundamentalGroupMulEquiv S) k n =
      wedgeCirclesSingularHomologyIsoGroupHomology S k n := by
  ext1
  rw [wedgeCirclesSingularHomologyIsoGroupHomology_hom]
  have h := (isEilenbergMacLaneSpaceOne_circle S).isAspherical
  exact h.singularHomologyIsoGroupHomology_hom_eq_of_path _ k n
    (wedgeCirclesClassifyingSpaceBasepointPath S)
    (classifyingSpaceFundamentalGroupMulEquiv_map_wedgeCirclesHomotopyEquivClassifyingSpace S)

end TauCeti.IsAspherical
