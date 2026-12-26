module

import LeanFormalizations.InfinityCosmos.CommonCounitPaths
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Test the two comparison maps on families and both possible triangle
choices at the walking arrow. The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory SimplicialCategory SSet MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

namespace LeanFormalizations.CommonCounitPathsTests

open InfinityCosmos HomotopyTwoCategory Quasicategories AdjunctionTriangles CommonCounit
open ContractibleLegPaths

universe v u

noncomputable section

section
variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
local notation "V" => SimplicialCategory.homEquiv'
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (e ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  [Quasicategory (sHom Y Y)] [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)]
local notation "W" => (eligibleCounitRepresentatives f g : SSet)

local notation "L" => leftSpace f g η ε
local notation "R" => rightSpace f g η ε

theorem families (α : RightFiller f g η e) (β : LeftFiller f g η e)
    (hc : ∃ adj : Bicategory.Adjunction f g, adj.counit = edgeTwoCell ε) :
    ∃ (x y : W _⦋0⦌), pt x.val = Transpose.vertex e ∧ pt y.val = Transpose.vertex ε ∧
      ∃ (l : L ⟶ cylinderMappingFiber x y) (r : R ⟶ cylinderMappingFiber x y),
        HasSimplicialHomotopyInverse (l ⊗ₘ r) ∧
        ∀ {T : SSet.{v}} (a : T ⟶ L) (b : T ⟶ R),
          lift a b ≫ (l ⊗ₘ r) = lift (a ≫ l) (b ≫ r) := by
  obtain ⟨x, y, hx, hy, l, r, _, _, h⟩ := CommonCounit.product f g η e ε α β hc
  refine ⟨x, y, hx, hy, l, r, h, ?_⟩
  intro T a b
  apply CartesianMonoidalCategory.hom_ext <;> simp

theorem oneReference (h : ∃ adj : Bicategory.Adjunction f g, adj.unit = edgeTwoCell η)
    (hc : ∃ adj : Bicategory.Adjunction f g, adj.counit = edgeTwoCell ε)
    (hd : ∃ adj : Bicategory.Adjunction f g, adj.counit = edgeTwoCell e) :
    ∃ (x y z : W _⦋0⦌), pt y.val = Transpose.vertex ε ∧ pt z.val = Transpose.vertex e ∧
      Span R (cylinderMappingFiber x y) ∧
      Span (leftSpace f g η e) (cylinderMappingFiber x z) := by
  obtain ⟨x, u⟩ := reference f g η h
  obtain ⟨y, hy, hr, _⟩ := u ε hc
  obtain ⟨z, hz, _, hl⟩ := u e hd
  exact ⟨x, y, z, hy, hz, hr, hl⟩

end

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)
private instance : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    ∃ (x : (eligibleCounitRepresentatives i i : SSet) _⦋0⦌),
      Span (rightSpace i i (Identity.unit A) (Identity.counit A)) (cylinderMappingFiber x x) ∧
      Span (leftSpace i i (Identity.unit A) (Identity.counit A)) (cylinderMappingFiber x x) := by
  obtain ⟨α, β, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨a, _, ha⟩ := (exists_adjunction_iff i i _ _).mpr ⟨β, α⟩
  obtain ⟨x, y, hx, hy, hr, hl⟩ := both_paths i i _ _ _ α β ⟨a, ha⟩
  have eq : x = y := by
    apply Subtype.ext
    simpa only [pt, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv (hx.trans hy.symm)
  subst y
  exact ⟨x, hr, hl⟩

end

end LeanFormalizations.CommonCounitPathsTests
