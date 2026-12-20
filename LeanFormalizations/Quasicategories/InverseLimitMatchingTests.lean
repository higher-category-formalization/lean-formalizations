module

import LeanFormalizations.Quasicategories.InverseLimitMatching
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits

open CategoryTheory Limits Opposite LeanFormalizations.Quasicategories.InverseLimitMatching

noncomputable section

private def reverseIndex : (Fin 2)ᵒᵖ ⥤ Fin 2 where
  obj i := i.unop.rev
  map f := homOfLE (Fin.rev_le_rev.mpr (leOfHom f.unop))

private abbrev F : (Fin 2)ᵒᵖ ⥤ Type :=
  reverseIndex ⋙ ComposableArrows.mk₁ (↾(fun b : Bool × Bool ↦ b.1))
private abbrev G : (Fin 2)ᵒᵖ ⥤ Type := (Functor.const _).obj PUnit
private def η : F ⟶ G where
  app _ := ↾fun _ ↦ PUnit.unit
  naturality _ _ _ := rfl

private abbrev zero : Set.Iio (1 : Fin 2) := ⟨0, by decide⟩

set_option backward.isDefEq.respectTransparency false in
private def select (j : Fin 2) :
    pullback (limMap (restrictMap η (Set.Iio j))) (matchingMap G j) ⟶ F.obj (op j) := by
  by_cases h : j = 0
  · subst j
    exact ↾fun _ ↦ true
  · have h' : j = 1 := by omega
    subst j
    exact ↾fun z ↦ (limit.π (restrict F (Set.Iio 1)) (op zero) (pullback.fst (limMap (restrictMap η (Set.Iio 1))) (matchingMap G 1) z), true)

set_option backward.isDefEq.respectTransparency false in
/-- Each actual matching comparison has a section. At stage 1 the first
coordinate is prescribed by the earlier stage and the second is freely chosen. -/
private theorem select_fac (j : Fin 2) : select j ≫ relativeComparison η j = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, relativeComparison_fst, Category.id_comp]
    apply limit.hom_ext
    intro k
    rw [Category.assoc, matchingMap_π]
    by_cases h : j = 0
    · subst j
      exact False.elim ((not_lt_of_ge (Fin.zero_le _)) k.unop.property)
    · have h' : j = 1 := by omega
      subst j
      have hk : k = op zero := by
        apply Opposite.unop_injective
        apply Subtype.ext
        have hlt : k.unop.val.val < 1 := k.unop.property
        change (k.unop.val : Fin 2) = 0
        apply Fin.ext
        omega
      subst k
      apply ConcreteCategory.hom_ext
      intro t
      simp [select, reverseIndex]
  · rw [Category.assoc, relativeComparison_snd, Category.id_comp]
    apply ConcreteCategory.hom_ext
    intro t
    exact @Subsingleton.elim PUnit _ _ _

private abbrev incl : PUnit ⟶ Bool := ↾fun _ ↦ false

private theorem lift_relative (j : Fin 2) : HasLiftingProperty incl (relativeComparison η j) where
  sq_hasLift {a b} sq := by
    let lift : Bool ⟶ F.obj (op j) := ↾fun x ↦ if x then select j (b true) else a PUnit.unit
    refine ⟨⟨{ l := lift, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply ConcreteCategory.hom_ext
      rintro ⟨⟩
      rfl
    · apply ConcreteCategory.hom_ext
      rintro (_ | _)
      · exact ConcreteCategory.congr_hom sq.w PUnit.unit
      · exact ConcreteCategory.congr_hom (select_fac j) (b true)

-- The previous matching stage sees the first coordinate, while the original
-- arrows (false,false) and (false,true) both have that same match.
example : ¬ Function.Injective (relativeComparison η (1 : Fin 2)) := by
  intro h
  have he : relativeComparison η (1 : Fin 2) (false, false) =
      relativeComparison η (1 : Fin 2) (false, true) := by
    let a : PUnit ⟶ F.obj (op (1 : Fin 2)) := ↾fun _ ↦ (false, false)
    let b : PUnit ⟶ F.obj (op (1 : Fin 2)) := ↾fun _ ↦ (false, true)
    have e : a ≫ relativeComparison η (1 : Fin 2) = b ≫ relativeComparison η (1 : Fin 2) := by
      apply pullback.hom_ext
      · simp only [Category.assoc, relativeComparison_fst]
        apply limit.hom_ext
        intro j
        have hj : j = op zero := by
          apply Opposite.unop_injective
          apply Subtype.ext
          have hlt : j.unop.val.val < 1 := j.unop.property
          change (j.unop.val : Fin 2) = 0
          apply Fin.ext
          omega
        subst j
        rw [Category.assoc, matchingMap_π, Category.assoc, matchingMap_π]
        rfl
      · apply ConcreteCategory.hom_ext
        intro t
        exact @Subsingleton.elim PUnit _ _ _
    exact ConcreteCategory.congr_hom e PUnit.unit
  have e := congrArg Prod.snd (h he)
  exact Bool.false_ne_true e

-- The lift on the actual inverse limit extends the prescribed endpoint and
-- commutes with the original comparison. The order is the full two-stage set.
example (a : PUnit ⟶ limit (restrict F (Set.univ : Set (Fin 2))))
    (b : Bool ⟶ limit (restrict G (Set.univ : Set (Fin 2))))
    (sq : CommSq a incl (limMap (restrictMap η (Set.univ : Set (Fin 2)))) b) :
    ∃ l : Bool ⟶ limit (restrict F (Set.univ : Set (Fin 2))),
      incl ≫ l = a ∧ l ≫ limMap (restrictMap η (Set.univ : Set (Fin 2))) = b := by
  let : HasLiftingProperty incl (limMap (restrictMap η (Set.univ : Set (Fin 2)))) :=
    hasLiftingProperty_limitMap_of_relativeComparisons η isLowerSet_univ incl (fun j _ ↦ lift_relative j)
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

example : List Lean.Name := [``restrict, ``restrictMap, ``matchingObject, ``matchingMap,
  ``matchingMap_π, ``matchingMap_naturality, ``relativeComparison, ``relativeComparison_fst,
  ``relativeComparison_snd, ``hasLiftingProperty_limitMap_of_relativeComparisons,
  ``rlp_limitMap_of_relativeComparisons, ``fibration_limitMap_of_relativeComparisons,
  ``trivialFibration_limitMap_of_relativeComparisons, ``trivialFibration_relativeComparisons_of_pointwise,
  ``trivialFibration_limitMap_of_pointwise, ``trivialFibration_relativeComparisons_of_pointwise_on_lowerSet,
  ``trivialFibration_limitMap_of_pointwise_on_lowerSet]
