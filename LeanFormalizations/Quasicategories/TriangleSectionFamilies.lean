module

public import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Gluing section families over a triangle

Compatible lifts of the two consecutive edges extend over a base triangle
through any left fibration. Tensoring the actual inner two-horn pushout
with an arbitrary parameter glues the given families. The left-anodyne
Cartesian lifting property extends the glued family to the triangle.

[HTT transport construction, §2.1.3](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L417-L438)
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty
open CartesianMonoidalCategory (fst)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- Reindexing a section family in its parameter is precomposition in the
parameter factor of its uncurried family. -/
theorem sectionSpaceHomEquiv_comp_parameter {B X Y K L : SSet.{u}} (p : X ⟶ Y)
    (g : B ⟶ Y) (h : K ⟶ sectionSpace p g) (f : L ⟶ K) :
    (sectionSpaceHomEquiv p g L (f ≫ h)).val =
      B ◁ f ≫ (sectionSpaceHomEquiv p g K h).val := by
  change uncurry ((f ≫ h) ≫ pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint g)) =
    B ◁ f ≫ uncurry (h ≫ pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint g))
  rw [Category.assoc, uncurry_natural_left]

/-- Restriction of a section family along a shape map is precomposition in
the shape factor of its uncurried family. -/
theorem sectionSpaceHomEquiv_comp_restriction {A B X Y K : SSet.{u}} (p : X ⟶ Y)
    (g : B ⟶ Y) (i : A ⟶ B) (h : K ⟶ sectionSpace p g) :
    (sectionSpaceHomEquiv p (i ≫ g) K (h ≫ sectionSpaceRestriction i p g)).val =
      i ▷ K ≫ (sectionSpaceHomEquiv p g K h).val := by
  change uncurry ((h ≫ sectionSpaceRestriction i p g) ≫
      pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint (i ≫ g))) =
    i ▷ K ≫ uncurry (h ≫ pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint g))
  have hr : sectionSpaceRestriction i p g ≫
      pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint (i ≫ g)) =
    pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint g) ≫ (pre i).app X :=
    pullback.lift_fst _ _ _
  rw [Category.assoc, hr, ← Category.assoc, uncurry_pre_app]

private theorem leftAnodyneExtensions_whiskerRight {A B : SSet.{u}} {i : A ⟶ B}
    (hi : leftAnodyneExtensions i) (K : SSet.{u}) :
    leftAnodyneExtensions (i ▷ K) := by
  let sq := Functor.PushoutObjObj.ofIsInitialRight (curriedTensor SSet) i (initial.to K)
    initialIsInitial
  change leftFibrations.llp (i ▷ K)
  refine (leftFibrations.llp.arrow_mk_iso_iff ?_).1
    (leftAnodyneExtensions_cartesianPushoutProduct hi sq.flipTensor)
  exact Arrow.isoMk (Iso.refl _) (β_ _ _)

/-- Compatible families on the consecutive edges of a base triangle extend
to a family on the whole triangle in a left fibration. -/
theorem exists_triangleFamily_of_leftFibrations {X Y K : SSet.{u}}
    (p : X ⟶ Y) (hp : leftFibrations p) (g : Δ[2] ⟶ Y)
    (f₀₁ f₁₂ : Δ[1] ⊗ K ⟶ X)
    (h₀₁ : f₀₁ ≫ p = fst _ _ ≫ stdSimplex.δ (2 : Fin 3) ≫ g)
    (h₁₂ : f₁₂ ≫ p = fst _ _ ≫ stdSimplex.δ (0 : Fin 3) ≫ g)
    (h : stdSimplex.δ (0 : Fin 2) ▷ K ≫ f₀₁ =
      stdSimplex.δ (1 : Fin 2) ▷ K ≫ f₁₂) :
    ∃ f : Δ[2] ⊗ K ⟶ X,
      stdSimplex.δ (2 : Fin 3) ▷ K ≫ f = f₀₁ ∧
      stdSimplex.δ (0 : Fin 3) ▷ K ≫ f = f₁₂ ∧ f ≫ p = fst _ _ ≫ g := by
  let i := (horn 2 (1 : Fin 3)).ι
  let s := (tensorRight K).map_isPushout horn₂₁.isPushout
  let a := s.desc f₀₁ f₁₂ h
  let b := fst (Δ[2] : SSet.{u}) K ≫ g
  have ha₀₁ : horn₂₁.ι₀₁ ▷ K ≫ a = f₀₁ := s.inl_desc _ _ _
  have ha₁₂ : horn₂₁.ι₁₂ ▷ K ≫ a = f₁₂ := s.inr_desc _ _ _
  have h01 : horn₂₁.ι₀₁ ▷ K ≫ i ▷ K = stdSimplex.δ (2 : Fin 3) ▷ K := by
    rw [← comp_whiskerRight, horn.ι_ι]
  have h12 : horn₂₁.ι₁₂ ▷ K ≫ i ▷ K = stdSimplex.δ (0 : Fin 3) ▷ K := by
    rw [← comp_whiskerRight, horn.ι_ι]
  let square : CommSq a (i ▷ K) p b := ⟨by
    apply s.hom_ext
    · change horn₂₁.ι₀₁ ▷ K ≫ a ≫ p = horn₂₁.ι₀₁ ▷ K ≫ i ▷ K ≫ b
      rw [← Category.assoc, ha₀₁, ← Category.assoc (horn₂₁.ι₀₁ ▷ K), h01, h₀₁]
      exact (CartesianMonoidalCategory.whiskerRight_fst_assoc _ _ _).symm
    · change horn₂₁.ι₁₂ ▷ K ≫ a ≫ p = horn₂₁.ι₁₂ ▷ K ≫ i ▷ K ≫ b
      rw [← Category.assoc, ha₁₂, ← Category.assoc (horn₂₁.ι₁₂ ▷ K), h12, h₁₂]
      exact (CartesianMonoidalCategory.whiskerRight_fst_assoc _ _ _).symm⟩
  have hi : leftAnodyneExtensions i := by
    intro _ _ q hq
    exact hq i (leftHornInclusions.intro 1 (by decide))
  obtain ⟨F⟩ := ((leftAnodyneExtensions_whiskerRight hi K) p hp).sq_hasLift square |>.exists_lift
  refine ⟨F.l, ?_, ?_, F.fac_right⟩
  · rw [← h01, Category.assoc, F.fac_left, ha₀₁]
  · rw [← h12, Category.assoc, F.fac_left, ha₁₂]

end LeanFormalizations.Quasicategories
