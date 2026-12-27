module

public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Actual boundary triangles and paths of length two

Cisinski, Higher Categories and Homotopical Algebra, 1.4.6 (printed p. 16).
A map from the boundary of the standard two-simplex is exactly three
original edges with their three agreeing endpoint pairs. A map from the
two-edge spine (the inner two-horn) is exactly a pair of composable edges.
Neither assertion requires a filling two-simplex or a quasicategory.

The boundary gluing adapts the multicoequalizer argument for horns in
Mathlib's HornColimits.lean (Joël Riou and Nick Ward, copyright 2025
Joël Riou), pinned at 56a005855ea17e0b0958f73ec801ae140b0a1679,
L140–155 and L213–237, under Apache-2.0; see LICENSES/Mathlib-Apache-2.0.txt.
All rights reserved. Original contributions are licensed MIT OR Apache-2.0.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The literal triangle with compatible original endpoint restrictions.
No two-simplex witnessing composition is part of this data. -/
@[ext] structure TriangleBoundaryData (X : SSet.{u}) where
  f : (Δ[1] : SSet.{u}) ⟶ X
  g : (Δ[1] : SSet.{u}) ⟶ X
  h : (Δ[1] : SSet.{u}) ⟶ X
  middle : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g
  source : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ h
  target : stdSimplex.δ (0 : Fin 2) ≫ g = stdSimplex.δ (0 : Fin 2) ≫ h

/-- The literal composable pair of original edges. -/
@[ext] structure ComposablePairData (X : SSet.{u}) where
  f : (Δ[1] : SSet.{u}) ⟶ X
  g : (Δ[1] : SSet.{u}) ⟶ X
  middle : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g

/-- The two-edge spine, as the actual union of its two standard edges, is
the inner two-horn. -/
theorem spineTwo_eq_innerHorn :
    stdSimplex.face.{u} {0, 1} ⊔ stdSimplex.face {1, 2} =
      (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex) :=
  horn₂₁.sq.sup_eq

private theorem boundaryFaceCompEq (a b : Fin 2) (i j : Fin 3)
    (w : SimplexCategory.δ a ≫ SimplexCategory.δ i =
      SimplexCategory.δ b ≫ SimplexCategory.δ j) :
    stdSimplex.δ.{u} a ≫ boundary.ι i = stdSimplex.δ b ≫ boundary.ι j := by
  apply (cancel_mono ((boundary.{u} 2).ι)).1
  simp only [Category.assoc, boundary.ι_ι]
  simpa only [Functor.map_comp, CosimplicialObject.δ] using
    congrArg (fun f : ⦋0⦌ ⟶ ⦋2⦌ ↦ stdSimplex.{u}.map f) w

private def triangleOfBoundary {X : SSet.{u}} (t : (∂Δ[2] : SSet.{u}) ⟶ X) :
    TriangleBoundaryData X where
  f := boundary.ι 2 ≫ t
  g := boundary.ι 0 ≫ t
  h := boundary.ι 1 ≫ t
  middle := by
    simpa only [← Category.assoc] using
      congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ ∂Δ[2] ↦ z ≫ t)
        (boundaryFaceCompEq 0 1 2 0 (by decide))
  source := by
    simpa only [← Category.assoc] using
      congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ ∂Δ[2] ↦ z ≫ t)
        (boundaryFaceCompEq 1 1 2 1 (by decide))
  target := by
    simpa only [← Category.assoc] using
      congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ ∂Δ[2] ↦ z ≫ t)
        (boundaryFaceCompEq 0 0 0 1 (by decide))

private def TriangleBoundaryData.faces {X : SSet.{u}} (t : TriangleBoundaryData X)
    (i : Fin 3) : (Δ[1] : SSet.{u}) ⟶ X :=
  match i with
  | 0 => t.g
  | 1 => t.h
  | 2 => t.f

private theorem TriangleBoundaryData.compatible {X : SSet.{u}} (t : TriangleBoundaryData X)
    (j k : Fin 3) (hjk : j < k) :
    stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ t.faces j =
      stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ t.faces k := by
  fin_cases j <;> fin_cases k <;>
    first
    | exact t.target
    | exact t.middle.symm
    | exact t.source.symm
    | exact False.elim ((by decide : ¬ ((0 : Fin 3) < 0)) hjk)
    | exact False.elim ((by decide : ¬ ((1 : Fin 3) < 0)) hjk)
    | exact False.elim ((by decide : ¬ ((1 : Fin 3) < 1)) hjk)
    | exact False.elim ((by decide : ¬ ((2 : Fin 3) < 0)) hjk)
    | exact False.elim ((by decide : ¬ ((2 : Fin 3) < 1)) hjk)
    | exact False.elim ((by decide : ¬ ((2 : Fin 3) < 2)) hjk)

private theorem boundaryTriangleDiagram :
    Subcomplex.MulticoequalizerDiagram (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex)
      (ι := Fin 3) (fun i ↦ stdSimplex.face {i}ᶜ)
      (fun i j ↦ stdSimplex.face {i, j}ᶜ) where
  iSup_eq := by rw [boundary_eq_iSup]
  eq_inf i j := by
    rw [stdSimplex.face_inter_face]
    congr
    aesop

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
open stdSimplex in
private noncomputable def boundaryTriangleMulticofork {X : SSet.{u}}
    (t : TriangleBoundaryData X) :
    Multicofork (boundaryTriangleDiagram.{u}.multispanIndex.toLinearOrder.map
      Subcomplex.toSSetFunctor) :=
  Multicofork.ofπ _ X (fun j ↦ (stdSimplex.faceSingletonComplIso j).inv ≫ t.faces j) (by
    rintro ⟨⟨a, b⟩, hab : a < b⟩
    dsimp
    rw [homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_pred_assoc _ _ hab,
      homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_castPred_assoc _ _ hab,
      t.compatible a b hab])

/-- The actual compatible triangle is glued to a map on the entire
boundary, including all degenerate simplices. -/
noncomputable def boundaryTriangleDesc {X : SSet.{u}} (t : TriangleBoundaryData X) :
    (∂Δ[2] : SSet.{u}) ⟶ X :=
  boundaryTriangleDiagram.{u}.isColimit'.desc (boundaryTriangleMulticofork t)

set_option backward.isDefEq.respectTransparency.types false in
private theorem boundaryTriangleDesc_fac {X : SSet.{u}} (t : TriangleBoundaryData X)
    (j : Fin 3) : boundary.ι j ≫ boundaryTriangleDesc t = t.faces j := by
  rw [← cancel_epi (stdSimplex.faceSingletonComplIso j).inv, ← Category.assoc,
    boundary.faceSingletonComplIso_inv_ι]
  simpa using! boundaryTriangleDiagram.{u}.isColimit'.fac
    (boundaryTriangleMulticofork t) (.right j)

/-- The first original edge is the original face 2 of the boundary map. -/
@[simp] theorem boundaryTriangleDesc_first {X : SSet.{u}} (t : TriangleBoundaryData X) :
    boundary.ι (2 : Fin 3) ≫ boundaryTriangleDesc t = t.f :=
  boundaryTriangleDesc_fac t 2

/-- The second original edge is the original face 0. -/
@[simp] theorem boundaryTriangleDesc_second {X : SSet.{u}} (t : TriangleBoundaryData X) :
    boundary.ι (0 : Fin 3) ≫ boundaryTriangleDesc t = t.g :=
  boundaryTriangleDesc_fac t 0

/-- The long original edge is the original face 1. -/
@[simp] theorem boundaryTriangleDesc_long {X : SSet.{u}} (t : TriangleBoundaryData X) :
    boundary.ι (1 : Fin 3) ≫ boundaryTriangleDesc t = t.h :=
  boundaryTriangleDesc_fac t 1

/-- The bijection asserted for a triangle in 1.4.6, with the actual original
three face restriction maps as forward function. -/
noncomputable def boundaryTriangleEquiv (X : SSet.{u}) :
    ((∂Δ[2] : SSet.{u}) ⟶ X) ≃ TriangleBoundaryData X :=
  Equiv.ofBijective triangleOfBoundary ⟨by
    intro s t H
    apply boundary.hom_ext
    intro i
    fin_cases i
    · exact congrArg TriangleBoundaryData.g H
    · exact congrArg TriangleBoundaryData.h H
    · exact congrArg TriangleBoundaryData.f H,
    by
      intro t
      refine ⟨boundaryTriangleDesc t, ?_⟩
      apply TriangleBoundaryData.ext
      · exact boundaryTriangleDesc_first t
      · exact boundaryTriangleDesc_second t
      · exact boundaryTriangleDesc_long t⟩

private theorem boundaryTriangleEquiv_first_aux {X : SSet.{u}} (t : (∂Δ[2] : SSet.{u}) ⟶ X) :
    (boundaryTriangleEquiv X t).f = boundary.ι (2 : Fin 3) ≫ t := rfl

@[simp] theorem boundaryTriangleEquiv_first {X : SSet.{u}} (t : (∂Δ[2] : SSet.{u}) ⟶ X) :
    (boundaryTriangleEquiv X t).f = boundary.ι (2 : Fin 3) ≫ t := boundaryTriangleEquiv_first_aux t

private theorem boundaryTriangleEquiv_second_aux {X : SSet.{u}} (t : (∂Δ[2] : SSet.{u}) ⟶ X) :
    (boundaryTriangleEquiv X t).g = boundary.ι (0 : Fin 3) ≫ t := rfl

@[simp] theorem boundaryTriangleEquiv_second {X : SSet.{u}} (t : (∂Δ[2] : SSet.{u}) ⟶ X) :
    (boundaryTriangleEquiv X t).g = boundary.ι (0 : Fin 3) ≫ t := boundaryTriangleEquiv_second_aux t

private theorem boundaryTriangleEquiv_long_aux {X : SSet.{u}} (t : (∂Δ[2] : SSet.{u}) ⟶ X) :
    (boundaryTriangleEquiv X t).h = boundary.ι (1 : Fin 3) ≫ t := rfl

@[simp] theorem boundaryTriangleEquiv_long {X : SSet.{u}} (t : (∂Δ[2] : SSet.{u}) ⟶ X) :
    (boundaryTriangleEquiv X t).h = boundary.ι (1 : Fin 3) ≫ t := boundaryTriangleEquiv_long_aux t

private def pairOfHorn {X : SSet.{u}} (t : (Λ[2, 1] : SSet.{u}) ⟶ X) :
    ComposablePairData X where
  f := horn₂₁.ι₀₁ ≫ t
  g := horn₂₁.ι₁₂ ≫ t
  middle := by
    simpa only [← Category.assoc] using
      congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ Λ[2, 1] ↦ z ≫ t) horn₂₁.isPushout.w

/-- The maps from the horn/spine are precisely the original pair of
composable edges, with both original legs as restriction maps. -/
noncomputable def hornTwoOnePairEquiv (X : SSet.{u}) :
    ((Λ[2, 1] : SSet.{u}) ⟶ X) ≃ ComposablePairData X :=
  Equiv.ofBijective pairOfHorn ⟨by
    intro s t H
    exact horn₂₁.isPushout.hom_ext (congrArg ComposablePairData.f H)
      (congrArg ComposablePairData.g H),
    by
      intro t
      let d := horn₂₁.isPushout.desc t.f t.g t.middle
      refine ⟨d, ?_⟩
      apply ComposablePairData.ext
      · exact horn₂₁.isPushout.inl_desc _ _ _
      · exact horn₂₁.isPushout.inr_desc _ _ _⟩

private theorem hornTwoOnePairEquiv_first_aux {X : SSet.{u}} (t : (Λ[2, 1] : SSet.{u}) ⟶ X) :
    (hornTwoOnePairEquiv X t).f = horn₂₁.ι₀₁ ≫ t := rfl

@[simp] theorem hornTwoOnePairEquiv_first {X : SSet.{u}} (t : (Λ[2, 1] : SSet.{u}) ⟶ X) :
    (hornTwoOnePairEquiv X t).f = horn₂₁.ι₀₁ ≫ t := hornTwoOnePairEquiv_first_aux t

private theorem hornTwoOnePairEquiv_second_aux {X : SSet.{u}} (t : (Λ[2, 1] : SSet.{u}) ⟶ X) :
    (hornTwoOnePairEquiv X t).g = horn₂₁.ι₁₂ ≫ t := rfl

@[simp] theorem hornTwoOnePairEquiv_second {X : SSet.{u}} (t : (Λ[2, 1] : SSet.{u}) ⟶ X) :
    (hornTwoOnePairEquiv X t).g = horn₂₁.ι₁₂ ≫ t := hornTwoOnePairEquiv_second_aux t

end LeanFormalizations.Quasicategories
