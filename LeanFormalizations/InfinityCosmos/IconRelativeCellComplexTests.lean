module

import LeanFormalizations.InfinityCosmos.IconRelativeCellComplex
import LeanFormalizations.Quasicategories.CategoricalEquivalences

open HomotopicalAlgebra CategoryTheory Limits EnrichedCategory MonoidalCategory SSet
open scoped Simplicial

universe u w v t

namespace LeanFormalizations.Quasicategories.IconRelativeCellComplexTests

open SimplicialWalkingArrow RightMappingComparison FixedFunctionMappingSpace
attribute [local instance] enrichedFunctorCategory

noncomputable section

variable {A B C D : SCat.{u}} {f : A ⟶ B} (p : C ⟶ D)
  {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {α : J → Type v} {K L : ∀ j, α j → SSet.{u}} {r : ∀ j a, K j a ⟶ L j a}
  (c : RelativeCellComplex.{t} (fun j a ↦ walkingSimplicialArrow.map (r j a)) f)

theorem relative
    (h : ∀ a : RelativeCellComplex.Cells c, Mono (r a.j a.i))
    (hp : ∀ x y : C, (MorphismProperty.monomorphisms SSet).rlp (p.map x y))
    (φ : B → C) {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (s : K ⟶ space φ)
    (a : L ⟶ space (φ ∘ f.obj)) (y : L ⟶ space (p.obj ∘ φ))
    (e : a ≫ post _ p = y ≫ pre _ f)
    (ha : s ≫ pre φ f = i ≫ a) (hy : s ≫ post φ p = i ≫ y) :
    ∃ z : L ⟶ space φ, i ≫ z = s ∧ z ≫ pre φ f = a ∧ z ≫ post φ p = y := by
  have := Icon.complex_trivial c p h hp φ
    i (inferInstanceAs (Mono i))
  have sq : CommSq s i (enrichedComparison f p φ) (pullback.lift a y e) := by
    constructor
    apply pullback.hom_ext
    · rw [Category.assoc, enrichedComparison_fst, Category.assoc, pullback.lift_fst, ha]
    · rw [Category.assoc, enrichedComparison_snd, Category.assoc, pullback.lift_snd, hy]
  refine ⟨sq.lift, sq.fac_left, ?_, ?_⟩
  · rw [← enrichedComparison_fst f p φ, ← Category.assoc, sq.fac_right, pullback.lift_fst]
  · rw [← enrichedComparison_snd f p φ, ← Category.assoc, sq.fac_right, pullback.lift_snd]

theorem zero (φ : B → C) :
    (MorphismProperty.monomorphisms SSet).rlp (enrichedComparison (𝟙 B) p φ) := by
  let d : RelativeCellComplex.{0}
      (fun (_ : Fin 1) (_ : Unit) ↦ walkingSimplicialArrow.map (𝟙 Δ[0])) (𝟙 B) :=
    { toTransfiniteCompositionOfShape :=
        TransfiniteCompositionOfShape.ofComposableArrows (ComposableArrows.mk₀ B)
      attachCells j hj := (hj (fun k _ ↦ le_of_eq (Subsingleton.elim k j))).elim }
  exact Icon.complex_rlp d p _ (fun a ↦
    (a.hj (fun k _ ↦ le_of_eq (Subsingleton.elim k a.j))).elim) φ

private def single {U V : SSet.{u}} (i : U ⟶ V) :
    RelativeCellComplex.{0} (fun (_ : Fin 2) (_ : Unit) ↦ walkingSimplicialArrow.map i)
      (walkingSimplicialArrow.map i) where
  toTransfiniteCompositionOfShape :=
    TransfiniteCompositionOfShape.ofComposableArrows
      (ComposableArrows.mk₁ (walkingSimplicialArrow.map i))
  attachCells j hj := by
    have h : j = 0 := by
      fin_cases j
      · rfl
      · exact (hj (isMax_top : IsMax (⊤ : Fin 2))).elim
    subst j
    exact
      { ι := Unit
        π := id
        cofan₁ := Cofan.mk _ (fun _ ↦ 𝟙 (asSCat U))
        cofan₂ := Cofan.mk _ (fun _ ↦ 𝟙 (asSCat V))
        isColimit₁ := Cofan.isColimitMkOfUnique (Iso.refl _) Unit
        isColimit₂ := Cofan.isColimitMkOfUnique (Iso.refl _) Unit
        m := walkingSimplicialArrow.map i
        hm := fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm
        g₁ := 𝟙 _
        g₂ := 𝟙 _
        isPushout := IsPushout.of_id_fst }

theorem oneCell {U V : SSet.{u}} (i : U ⟶ V) [Mono i]
    (hq : ∀ x y : C, Quasicategory (p.obj x ⟶[SSet] p.obj y))
    (hp : ∀ x y : C, quasicategoryIsofibrations (p.map x y))
    (φ : asSCat V → C) :
    categoricalFibrations (enrichedComparison (walkingSimplicialArrow.map i) p φ) :=
  Icon.complex_categorical (single i) p (fun _ ↦ inferInstanceAs (Mono i)) hq hp φ

end

end LeanFormalizations.Quasicategories.IconRelativeCellComplexTests
