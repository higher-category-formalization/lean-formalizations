module

public import LeanFormalizations.InfinityCosmos.HomotopyOppositeAdjunction
public import LeanFormalizations.InfinityCosmos.ReverseAdjunctionTrace
import all LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
public import LeanFormalizations.InfinityCosmos.ImageAdjunctionTetrahedra
import all LeanFormalizations.InfinityCosmos.PrescribedAdjunctionFillers
import all LeanFormalizations.InfinityCosmos.JointTetrahedronFamilies

/-!
# The actual adjunction families in the enriched opposite

Reverse 1-cells as in *Elements* Definition 1.4.1 and Digression 1.4.2.
The triangles of Definition 2.1.1 exchange places while their parameter,
the unit, and the counit keep their direction. For the finite data of
[A2 §1](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md),
the two halves of the counit square exchange places too. This identifies
the opposite horns before invoking symmetry of the joint pullback.
-/

public section

open CategoryTheory SimplicialCategory MonoidalCategory Opposite SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles

open HomotopyTwoCategory Quasicategories JointTetrahedron

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
local notation "V" => SimplicialCategory.homEquiv'
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

local notation "F" => opOneCell g
local notation "G" => opOneCell f

theorem opposite_unit (adj : Bicategory.Adjunction f g) (h : adj.unit = edgeTwoCell η) :
    (opAdjunction adj).unit = edgeTwoCell (f := 𝟙 (of (op X))) (g := F ≫ G) η :=
  congrArg opTwoCell h

theorem opposite_counit (adj : Bicategory.Adjunction f g) (h : adj.counit = edgeTwoCell ε) :
    (opAdjunction adj).counit = edgeTwoCell (f := G ≫ F) (g := 𝟙 (of (op Y))) ε :=
  congrArg opTwoCell h

/-- Retain each left triangle as a right triangle with precisely the same parameter. -/
def leftOpposite : leftSpace f g η ε ≅ rightSpace F G η ε := Iso.refl _

/-- Retain each right triangle as a left triangle. -/
def rightOpposite : rightSpace f g η ε ≅ leftSpace F G η ε := Iso.refl _

@[reassoc] theorem leftOpposite_diagram :
    (leftOpposite f g η ε).hom ≫ rightDiagram F G η ε = leftDiagram f g η ε :=
  Category.id_comp _

@[reassoc] theorem rightOpposite_diagram :
    (rightOpposite f g η ε).hom ≫ leftDiagram F G η ε = rightDiagram f g η ε :=
  Category.id_comp _

variable (α : RightFiller f g η ε) (β : LeftFiller f g η ε)

def leftFillerOpposite : LeftFiller f g η ε ≃ RightFiller F G η ε := Equiv.refl _
def rightFillerOpposite : RightFiller f g η ε ≃ LeftFiller F G η ε := Equiv.refl _

local notation "α'" => rightFillerOpposite f g η ε α
local notation "β'" => leftFillerOpposite f g η ε β

theorem leftFillerOpposite_simplex : (β').simplex = β.simplex := by rfl
theorem rightFillerOpposite_simplex : (α').simplex = α.simplex := by rfl

theorem omega_opposite :
    (omega F G η ε β').diagram = (tau f g η ε β).diagram := by
  obtain ⟨a, b, c⟩ := omega_faces F G η ε β'
  obtain ⟨d, e, h⟩ := tau_faces f g η ε β
  apply horn.hom_ext'
  intro j hj
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 3 := by revert j; decide
  · exact b.trans e.symm
  · exact c.trans h.symm
  · exact a.trans d.symm

theorem tau_opposite :
    (tau F G η ε α').diagram = (omega f g η ε α).diagram := by
  obtain ⟨a, b, c⟩ := tau_faces F G η ε α'
  obtain ⟨d, e, h⟩ := omega_faces f g η ε α
  apply horn.hom_ext'
  intro j hj
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 3 := by revert j; decide
  · exact b.trans e.symm
  · exact c.trans h.symm
  · exact a.trans d.symm

private theorem swapped {Q : SSet.{v}} {b c : (∂Δ[2] : SSet) ⟶ Q}
    (s t : Side b) (s' t' : Side c) (hs : s'.diagram = t.diagram)
    (ht : t'.diagram = s.diagram) :
    ∃ e : joint s t ≅ joint s' t', ∀ {K : SSet.{v}} (a : K ⟶ joint s t),
      (unpack s' t' (a ≫ e.hom)).val = (unpack s t a).val.swap := by
  have hc : c = b := by rw [← s'.fixed, hs, t.fixed]
  subst c
  have u : s' = t := by cases s'; cases hs; rfl
  have w : t' = s := by cases t'; cases ht; rfl
  subst s' t'
  refine ⟨exchange s t, ?_⟩
  intro K a
  simp only [unpack, Category.assoc, exchange_first, exchange_second]
  rfl

local notation "O" => omega f g η ε α
local notation "T" => tau f g η ε β
local notation "O'" => omega F G η ε β'
local notation "T'" => tau F G η ε α'

/-- Exchange the two actual horns over the same 013 face. -/
def oppositeTetrahedra : tetrahedra f g η ε α β ≅ tetrahedra F G η ε β' α' :=
  (swapped O T O' T' (omega_opposite f g η ε β) (tau_opposite f g η ε α)).choose

variable {K : SSet.{v}}

theorem oppositeTetrahedra_diagrams (a : K ⟶ tetrahedra f g η ε α β) :
    (unpack O' T' (a ≫ (oppositeTetrahedra f g η ε α β).hom)).val =
      (unpack O T a).val.swap :=
  (swapped O T O' T' (omega_opposite f g η ε β) (tau_opposite f g η ε α)).choose_spec a

theorem oppositeTetrahedra_common (a : K ⟶ tetrahedra f g η ε α β) :
    stdSimplex.δ 2 ▷ K ≫ (unpack O' T' (a ≫ (oppositeTetrahedra f g η ε α β).hom)).val.1 =
      stdSimplex.δ 2 ▷ K ≫ (unpack O T a).val.1 := by
  rw [oppositeTetrahedra_diagrams]
  exact (unpack O T a).property.2.2.symm

theorem oppositeTetrahedra_inv_diagrams (a : K ⟶ tetrahedra F G η ε β' α') :
    (unpack O T (a ≫ (oppositeTetrahedra f g η ε α β).inv)).val =
      (unpack O' T' a).val.swap := by
  have h := oppositeTetrahedra_diagrams f g η ε α β (a ≫ (oppositeTetrahedra f g η ε α β).inv)
  have k := congrArg (fun b ↦ (unpack O' T' b).val)
    (show (a ≫ (oppositeTetrahedra f g η ε α β).inv) ≫
      (oppositeTetrahedra f g η ε α β).hom = a by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])
  exact congrArg Prod.swap (h.symm.trans k)

/-- The vertex in the opposite triangle space is the transported filler. -/
theorem leftOpposite_vertex :
    (leftOpposite f g η ε).hom.app _ (leftVertexEquiv f g η ε β) =
      rightVertexEquiv F G η ε β' := by rfl

theorem rightOpposite_vertex :
    (rightOpposite f g η ε).hom.app _ (rightVertexEquiv f g η ε α) =
      leftVertexEquiv F G η ε α' := by rfl

/-- Exchange commutes with passage to the original enriched image, as an
equality of ordinary tetrahedron diagrams. -/
theorem opposite_image {D : Type*} [Category.{v} D] [SimplicialCategory D]
    (P : EnrichedFunctor SSet.{v} C D)
    [Quasicategory (sHom Y Y)] [Quasicategory (sHom (P.obj Y) (P.obj Y))]
    (a : K ⟶ tetrahedra f g η ε α β) :
    let f₁ := imageArrow P f
    let g₁ := imageArrow P g
    let η₁ := imageUnit f g η P
    let ε₁ := imageCounit f g ε P
    let α₁ := imageRight f g η ε α P
    let β₁ := imageLeft f g η ε β P
    let t := (unpack O' T' (a ≫ (oppositeTetrahedra f g η ε α β).hom)).val
    (unpack (omega (opOneCell g₁) (opOneCell f₁) η₁ ε₁ (leftFillerOpposite f₁ g₁ η₁ ε₁ β₁))
      (tau (opOneCell g₁) (opOneCell f₁) η₁ ε₁ (rightFillerOpposite f₁ g₁ η₁ ε₁ α₁))
      ((a ≫ imageTetrahedraMap f g η ε α β P) ≫
        (oppositeTetrahedra f₁ g₁ η₁ ε₁ α₁ β₁).hom)).val =
      (t.1 ≫ P.map Y Y, t.2 ≫ P.map Y Y) := by
  dsimp only
  rw [oppositeTetrahedra_diagrams, oppositeTetrahedra_diagrams]
  exact congrArg Prod.swap (imageTetrahedraMap_diagrams f g η ε α β P a)

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles
