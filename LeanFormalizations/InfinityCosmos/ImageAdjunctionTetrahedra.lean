module

public import LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
public import LeanFormalizations.InfinityCosmos.JointTetrahedronFamilies
import all LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
import all LeanFormalizations.InfinityCosmos.JointTetrahedronFamilies

/-!
# Joint tetrahedra of the image adjunction data

The two triangle maps determine actual image fillers. Their whiskerings and
the two halves of the counit square form precisely the postcomposed horns of
[A2 §1](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#1-statement-and-conventions).
Thus the comparison lands over the specified image triangles, where the
higher path calculation can be applied again.

The [horn API](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean#L160-L166)
is by Joël Riou and Nick Ward (Mathlib, Apache-2.0).
-/

public section

open CategoryTheory SimplicialCategory SSet
open scoped Simplicial

universe v u w

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles

open HomotopyTwoCategory Quasicategories JointTetrahedron

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y Z : C}

local notation "V" => SimplicialCategory.homEquiv'

variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
  {D : Type w} [Category.{v} D] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D)

local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g
local notation "η'" => imageUnit f g η F
local notation "ε'" => imageCounit f g ε F

/-- Read the image of the Right triangle through its space of choices. -/
def imageRight : RightFiller Ff Fg η' ε' :=
  (rightVertexEquiv Ff Fg η' ε').symm
    ((rightMap f g η ε F).app _ (rightVertexEquiv f g η ε α))

theorem imageRight_simplex :
    (imageRight f g η ε α F).simplex = (F.map Y X).app _ α.simplex := by
  apply SSet.yonedaEquiv.symm.injective
  apply (functionSpaceVertexEquiv Δ[2] (sHom (F.obj Y) (F.obj X))).injective
  rw [← rightVertexEquiv_diagram, imageRight, Equiv.apply_symm_apply,
    ← NatTrans.comp_app_apply, ← Category.assoc, rightMap_diagram, Category.assoc,
    extensionCorePostcomp, equivalenceCoreMap_ι, ← Category.assoc,
    NatTrans.comp_app_apply, rightVertexEquiv_diagram, functionSpaceVertexEquiv_post,
    SSet.yonedaEquiv_symm_comp]

/-- Read the image of the Left triangle through its space of choices. -/
def imageLeft : LeftFiller Ff Fg η' ε' :=
  (leftVertexEquiv Ff Fg η' ε').symm
    ((leftMap f g η ε F).app _ (leftVertexEquiv f g η ε β))

theorem imageLeft_simplex :
    (imageLeft f g η ε β F).simplex = (F.map X Y).app _ β.simplex := by
  apply SSet.yonedaEquiv.symm.injective
  apply (functionSpaceVertexEquiv Δ[2] (sHom (F.obj X) (F.obj Y))).injective
  rw [← leftVertexEquiv_diagram, imageLeft, Equiv.apply_symm_apply,
    ← NatTrans.comp_app_apply, ← Category.assoc, leftMap_diagram, Category.assoc,
    extensionCorePostcomp, equivalenceCoreMap_ι, ← Category.assoc,
    NatTrans.comp_app_apply, leftVertexEquiv_diagram, functionSpaceVertexEquiv_post,
    SSet.yonedaEquiv_symm_comp]

private theorem mapPair (a : (sHom X Y) _⦋2⦌) (b : (sHom Y Z) _⦋2⦌) :
    (F.map X Z).app _ ((sHomComp X Y Z).app _ (a, b)) =
      (sHomComp (F.obj X) (F.obj Y) (F.obj Z)).app _
        ((F.map X Y).app _ a, (F.map Y Z).app _ b) :=
  congrArg (fun k ↦ k.app _ (a, b)) (F.map_comp X Y Z)

/-- Postcomposition preserves all three prescribed faces of the omega horn. -/
theorem omega_image :
    (omega f g η ε α).diagram ≫ F.map Y Y =
      (omega Ff Fg η' ε' (imageRight f g η ε α F)).diagram := by
  obtain ⟨h₃, h₀, h₁⟩ := omega_faces f g η ε α
  obtain ⟨k₃, k₀, k₁⟩ := omega_faces Ff Fg η' ε' (imageRight f g η ε α F)
  apply horn.hom_ext'
  intro j hj
  rw [← Category.assoc]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 3 := by revert j; decide
  · erw [h₀, k₀, SSet.yonedaEquiv_symm_comp, mapPair, σ_naturality_apply,
      σ_naturality_apply, imageCounit_edge]
  · erw [h₁, k₁, SSet.yonedaEquiv_symm_comp, σ_naturality_apply, imageCounit_edge]
  · erw [h₃, k₃, SSet.yonedaEquiv_symm_comp, mapPair, imageRight_simplex,
      Edge.CompStruct.idCompId_simplex, Edge.CompStruct.idCompId_simplex,
      σ_naturality_apply, σ_naturality_apply, vertex]

/-- Postcomposition preserves all three prescribed faces of the tau horn. -/
theorem tau_image :
    (tau f g η ε β).diagram ≫ F.map Y Y =
      (tau Ff Fg η' ε' (imageLeft f g η ε β F)).diagram := by
  obtain ⟨h₃, h₀, h₁⟩ := tau_faces f g η ε β
  obtain ⟨k₃, k₀, k₁⟩ := tau_faces Ff Fg η' ε' (imageLeft f g η ε β F)
  apply horn.hom_ext'
  intro j hj
  rw [← Category.assoc]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 3 := by revert j; decide
  · erw [h₀, k₀, SSet.yonedaEquiv_symm_comp, mapPair, σ_naturality_apply,
      σ_naturality_apply, imageCounit_edge]
  · erw [h₁, k₁, SSet.yonedaEquiv_symm_comp, σ_naturality_apply, imageCounit_edge]
  · erw [h₃, k₃, SSet.yonedaEquiv_symm_comp, mapPair, imageLeft_simplex,
      Edge.CompStruct.idCompId_simplex, Edge.CompStruct.idCompId_simplex,
      σ_naturality_apply, σ_naturality_apply, vertex]

private theorem alongSides {Q R : SSet.{v}} [Q.Quasicategory] [R.Quasicategory]
    {b : (∂Δ[2] : SSet) ⟶ Q} {c : (∂Δ[2] : SSet) ⟶ R}
    (s t : Side b) (m : Q ⟶ R) (s' t' : Side c)
    (hs : s.diagram ≫ m = s'.diagram) (ht : t.diagram ≫ m = t'.diagram) :
    ∃ k : joint s t ⟶ joint s' t',
      (∀ (K : SSet.{v}) (a : K ⟶ joint s t),
        (unpack s' t' (a ≫ k)).val =
          ((unpack s t a).val.1 ≫ m, (unpack s t a).val.2 ≫ m)) ∧
      (categoricalEquivalences m → HasSimplicialHomotopyInverse k) := by
  have hc : c = b ≫ m := by rw [← s'.fixed, ← hs, ← Category.assoc, s.fixed]
  subst c
  have es : s' = s.post m := by cases s'; cases hs; rfl
  have et : t' = t.post m := by cases t'; cases ht; rfl
  subst s' t'
  exact ⟨jointMap s t m, fun _ a ↦ unpack_post s t a m,
    hasSimplicialHomotopyInverse_jointMap s t m⟩

local notation "α'" => imageRight f g η ε α F
local notation "β'" => imageLeft f g η ε β F

variable [Quasicategory (sHom Y Y)] [Quasicategory (sHom (F.obj Y) (F.obj Y))]

/- A family of joint tetrahedra is sent to the two postcomposed diagrams
over the specified image triangles. Only the equivalence on the counit
endomorphisms is needed for this map to be a homotopy equivalence. -/
private theorem image_tetrahedra :
    ∃ k : tetrahedra f g η ε α β ⟶ tetrahedra Ff Fg η' ε' α' β',
      (∀ (K : SSet.{v}) (a : K ⟶ tetrahedra f g η ε α β),
        (tetrahedraEquiv Ff Fg η' ε' α' β' K (a ≫ k)).val =
          ((tetrahedraEquiv f g η ε α β K a).val.1 ≫ F.map Y Y,
           (tetrahedraEquiv f g η ε α β K a).val.2 ≫ F.map Y Y)) ∧
      (categoricalEquivalences (F.map Y Y) → HasSimplicialHomotopyInverse k) :=
  alongSides _ _ _ _ _ (omega_image f g η ε α F) (tau_image f g η ε β F)

/-- Postcompose both tetrahedra, retaining the actual image triangles. -/
def imageTetrahedraMap : tetrahedra f g η ε α β ⟶ tetrahedra Ff Fg η' ε' α' β' :=
  (image_tetrahedra f g η ε α β F).choose

/-- The common face may vary over any simplicial parameter. -/
theorem imageTetrahedraMap_diagrams {K : SSet.{v}} (a : K ⟶ tetrahedra f g η ε α β) :
    (tetrahedraEquiv Ff Fg η' ε' α' β' K (a ≫ imageTetrahedraMap f g η ε α β F)).val =
      ((tetrahedraEquiv f g η ε α β K a).val.1 ≫ F.map Y Y,
       (tetrahedraEquiv f g η ε α β K a).val.2 ≫ F.map Y Y) :=
  (image_tetrahedra f g η ε α β F).choose_spec.1 K a

/-- Local equivalence on the endomorphisms at Y suffices. -/
theorem hasSimplicialHomotopyInverse_imageTetrahedraMap
    (h : categoricalEquivalences (F.map Y Y)) :
    HasSimplicialHomotopyInverse (imageTetrahedraMap f g η ε α β F) :=
  (image_tetrahedra f g η ε α β F).choose_spec.2 h

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles
