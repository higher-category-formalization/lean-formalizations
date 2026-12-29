module

import LeanFormalizations.Quasicategories.EnrichedHomLimits
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

open CategoryTheory Limits EnrichedCategory MonoidalCategory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.EnrichedHomLimitsTests

open RightMappingComparison SimplicialWalkingArrow EnrichedHomDiagrams
attribute [local instance] enrichedFunctorCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev U := 𝟙_ SSet.{0}
private abbrev B : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool
private def pick (b : Bool) : U ⟶ B := SSet.const b
private abbrev p := walkingSimplicialArrow.map (pick true)
private abbrev c := idFork (f := p) rfl

-- Equalizing two copies of the same nonidentity functor gives the identity
-- fork. On its forward Hom the first projection is the identity, while the
-- second picks true (and not false). Both equations concern the original lift.
example : ∀ s : Cone (homDiagram (coneLabel c .source) (coneLabel c .target)),
    let l := (homIsLimit c (isLimitIdFork rfl) .source .target).lift s
    l = s.π.app .zero ∧ l ≫ pick true = s.π.app .one := by
  intro s l
  let h := homIsLimit c (isLimitIdFork rfl) .source .target
  have h₀ := h.fac s WalkingParallelPair.zero
  have h₁ := h.fac s WalkingParallelPair.one
  change l ≫ 𝟙 U = _ at h₀
  change l ≫ (𝟙 U ≫ pick true) = _ at h₁
  exact ⟨(Category.comp_id l).symm.trans h₀, (congrArg (l ≫ ·) (Category.id_comp (pick true)).symm).trans h₁⟩

-- Coincident endpoint labels compute an endomorphism Hom, not the free forward edge.
example : (homCone c .source .source).pt = U ∧ (homCone c .source .source).π.app .one = 𝟙 U := by
  exact ⟨rfl, Category.id_comp _⟩

private abbrev P := parallelPair (pick true) (pick true)
private abbrev E := P ⋙ walkingSimplicialArrow
private abbrev z := sourceLabel (𝟙 E)
private abbrev z' := targetLabel (𝟙 E)
private def taut : Family z z' P := ⟨𝟙 E, fun _ ↦ ⟨rfl, rfl⟩⟩
private abbrev chooseTrue : (Functor.const WalkingParallelPair).obj U ⟶ P :=
  (idFork (f := pick true) rfl).π

-- Restrict a varying walking family along a nonidentity parameter at stage one.
-- Its extension is the identity on both the one-point and the two-point forward Hom.
example : let a := restrict chooseTrue taut
    (read a).app .one = pick true ∧ ∃ b : P ⟶ homDiagram z z',
      chooseTrue ≫ b = read a ∧ b.app .one = 𝟙 B := by
  intro a
  have h := read_restrict chooseTrue taut
  have h₁ := NatTrans.congr_app h WalkingParallelPair.one
  have unit : (read taut).app .one = 𝟙 B := Category.comp_id _
  change (read a).app .one = (𝟙 U ≫ pick true) ≫ (read taut).app .one at h₁
  rw [unit, Category.comp_id, Category.id_comp] at h₁
  exact ⟨h₁, read taut, h.symm, unit⟩
private abbrev H := parallelPair (pick false) (pick true)
private abbrev D := H ⋙ walkingSimplicialArrow
private def x : Label D where obj _ := .source; naturality _ := rfl
private def y : Label D where obj _ := .target; naturality _ := rfl
private abbrev K₀ : U.Subcomplex := ⊥
private abbrev K := (Functor.const WalkingParallelPair).obj (K₀ : SSet.{0})
private abbrev L := (Functor.const WalkingParallelPair).obj U
private abbrev i : K ⟶ L := (Functor.const WalkingParallelPair).map K₀.ι
private def top : K ⟶ homDiagram x y where
  app _ := Subcomplex.isInitialBot.to _
  naturality _ _ _ := Subcomplex.isInitialBot.hom_ext _ _

-- A natural extension cannot be chosen from the stagewise extensions: the
-- two parallel transitions force its target vertex to be both false and true.
example : (∀ j, ∃ b : L.obj j ⟶ (homDiagram x y).obj j, i.app j ≫ b = top.app j) ∧
    ¬ ∃ b : L ⟶ homDiagram x y, i ≫ b = top := by
  constructor
  · rintro (⟨⟩ | ⟨⟩)
    · exact ⟨𝟙 U, Subcomplex.isInitialBot.hom_ext _ _⟩
    · exact ⟨pick true, Subcomplex.isInitialBot.hom_ext _ _⟩
  · rintro ⟨b, _⟩
    have h₀ := congrArg (fun f : U ⟶ B ↦ f.app (op ⦋0⦌) PUnit.unit) (b.naturality WalkingParallelPairHom.left)
    have h₁ := congrArg (fun f : U ⟶ B ↦ f.app (op ⦋0⦌) PUnit.unit) (b.naturality WalkingParallelPairHom.right)
    change (b.app .one).app _ PUnit.unit = false at h₀
    change (b.app .one).app _ PUnit.unit = true at h₁
    exact Bool.noConfusion (h₀.symm.trans h₁)

end
end LeanFormalizations.Quasicategories.EnrichedHomLimitsTests
