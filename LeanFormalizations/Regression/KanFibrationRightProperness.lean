import LeanFormalizations.Quasicategories.KanFibrationRightProperness

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.Cisinski3128

section Tests

/-- A nonidentity projection onto a raw standard 1-simplex; the point
    factor is terminal. The original base is not required to be Kan. -/
private noncomputable def pointProductIso (B : SSet.{u}) :
    ((Δ[0] : SSet.{u}) ⨯ B) ≅ B where
  hom := prod.snd
  inv := prod.lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B)
  hom_inv_id := by
    apply prod.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  inv_hom_id := by simp

private theorem pointProduct_fibration (B : SSet.{u}) :
    Fibration (prod.snd : ((Δ[0] : SSet.{u}) ⨯ B) ⟶ B) := by
  let : IsIso (prod.snd : ((Δ[0] : SSet.{u}) ⨯ B) ⟶ B) :=
    inferInstanceAs (IsIso (pointProductIso B).hom)
  exact (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.of_isIso _ _)

/-- Distinct outer horn endpoints on the actual non-Kan standard interval:
    the base-change map is the total-space projection of the chosen square. -/
example :
    IsIso (toKanHomotopyCategory.map
      (pullback.snd (horn 1 (0 : Fin 2)).ι
        (prod.snd : ((Δ[0] : SSet.{u}) ⨯ (Δ[1] : SSet.{u})) ⟶ Δ[1]))) := by
  let p : ((Δ[0] : SSet.{u}) ⨯ (Δ[1] : SSet.{u})) ⟶ Δ[1] := prod.snd
  let : Fibration p := pointProduct_fibration _
  exact baseChange_weq_of_kanFibration (IsPullback.of_hasPullback (horn 1 (0 : Fin 2)).ι p)
    (isIso_toKanHomotopyCategory_map_of_anodyneExtensions (anodyneExtensions.horn_ι (0 : Fin 2)))

example :
    IsIso (toKanHomotopyCategory.map
      (pullback.snd (horn 1 (1 : Fin 2)).ι
        (prod.snd : ((Δ[0] : SSet.{u}) ⨯ (Δ[1] : SSet.{u})) ⟶ Δ[1]))) := by
  let p : ((Δ[0] : SSet.{u}) ⨯ (Δ[1] : SSet.{u})) ⟶ Δ[1] := prod.snd
  let : Fibration p := pointProduct_fibration _
  exact baseChange_weq_of_kanFibration (IsPullback.of_hasPullback (horn 1 (1 : Fin 2)).ι p)
    (isIso_toKanHomotopyCategory_map_of_anodyneExtensions (anodyneExtensions.horn_ι (1 : Fin 2)))

/-- The OTHER projection of the actual square, testing the second assertion
    on a trivial projection over the same raw interval. -/
example (k : Fin 2) :
    IsIso (toKanHomotopyCategory.map
      (pullback.fst (horn 1 k).ι
        (prod.snd : ((Δ[0] : SSet.{u}) ⨯ (Δ[1] : SSet.{u})) ⟶ Δ[1]))) := by
  let p : ((Δ[0] : SSet.{u}) ⨯ (Δ[1] : SSet.{u})) ⟶ Δ[1] := prod.snd
  let : Fibration p := pointProduct_fibration _
  let : IsIso p := inferInstanceAs (IsIso (pointProductIso (Δ[1] : SSet.{u})).hom)
  exact baseChange_trivial_kanFibration (IsPullback.of_hasPullback (horn 1 k).ι p)
    (by infer_instance)

#print axioms pointProductIso
#print axioms pointProduct_fibration

end Tests

end LeanFormalizations.Quasicategories.Cisinski3128
