module

import LeanFormalizations.Quasicategories.GridChainNerveCover
import Mathlib.Tactic.FinCases

/-! The two genuine maximal chains of a square have different middle
vertices, and the lower-chain middle vertex is absent from the other
chain nerve. Test the actual inclusion maps, not an abstract poset union. -/

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.GridChainNerveCoverTests

open SSet Opposite

noncomputable section

private abbrev Grid := Fin 2 × Fin 2

private def lower (i : Fin 3) : Grid :=
  if i = 0 then (0,0) else if i = 1 then (1,0) else (1,1)

private def upper (i : Fin 3) : Grid :=
  if i = 0 then (0,0) else if i = 1 then (0,1) else (1,1)

private theorem lowerStrict : StrictMono lower := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [lower, Prod.lt_iff, Fin.lt_def]

private theorem upperStrict : StrictMono upper := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [upper, Prod.lt_iff, Fin.lt_def]

private def lowerP : GridMaximalChain 1 1 :=
  ⟨Set.range lower, lowerStrict.monotone.isChain_range,
    by rw [Nat.card_range_of_injective lowerStrict.injective, Nat.card_fin]⟩

private def upperP : GridMaximalChain 1 1 :=
  ⟨Set.range upper, upperStrict.monotone.isChain_range,
    by rw [Nat.card_range_of_injective upperStrict.injective, Nat.card_fin]⟩

private abbrev lowerMid : (nerve (ULift.{0} (↥lowerP.1))) _⦋0⦌ :=
  ComposableArrows.mk₀ (ULift.up ⟨lower 1, ⟨1, rfl⟩⟩)

private abbrev upperMid : (nerve (ULift.{0} (↥upperP.1))) _⦋0⦌ :=
  ComposableArrows.mk₀ (ULift.up ⟨upper 1, ⟨1, rfl⟩⟩)

private abbrev lowV := (gridChainNerveMap lowerP).app (op ⦋0⦌) lowerMid
private abbrev upV := (gridChainNerveMap upperP).app (op ⦋0⦌) upperMid

example : Mono (gridChainNerveMap.{0} lowerP) ∧ Mono (gridChainNerveMap.{0} upperP) :=
  ⟨mono_gridChainNerveMap _, mono_gridChainNerveMap _⟩

example : prodStdSimplex.objEquiv lowV 0 = ((1 : Fin 2), (0 : Fin 2)) ∧
    prodStdSimplex.objEquiv upV 0 = ((0 : Fin 2), (1 : Fin 2)) := by
  constructor <;> rw [gridChainNerveMap_objEquiv_apply] <;> rfl

example : lowV ≠ upV := by
  intro h
  have e := congrArg (fun z ↦ prodStdSimplex.objEquiv z (0 : Fin 1)) h
  simp only [gridChainNerveMap_objEquiv_apply] at e
  change ((1 : Fin 2), (0 : Fin 2)) = ((0 : Fin 2), (1 : Fin 2)) at e
  exact (by decide : ¬ (1 : Fin 2) = 0) (congrArg Prod.fst e)

private theorem lowerMid_not_upperChain : ((1 : Fin 2), (0 : Fin 2)) ∉ upperP.1 := by
  change ((1 : Fin 2), (0 : Fin 2)) ∉ Set.range upper
  rintro ⟨j, h⟩
  fin_cases j <;> simp [upper] at h

-- The actual range of one monomorphism does not contain the other
-- chain's middle vertex, although the entire family covers the square.
example : lowV ∉ (Subcomplex.range (gridChainNerveMap.{0} upperP)).obj (op ⦋0⦌) := by
  rintro ⟨s, h⟩
  have e := congrArg (fun z ↦ prodStdSimplex.objEquiv z (0 : Fin 1)) h
  simp only [gridChainNerveMap_objEquiv_apply] at e
  change (s.obj (0 : Fin 1)).down.val = ((1 : Fin 2), (0 : Fin 2)) at e
  have hm := (s.obj (0 : Fin 1)).down.property
  rw [e] at hm
  exact lowerMid_not_upperChain hm

example : (⨆ P : GridMaximalChain 1 1,
    Subcomplex.range (gridChainNerveMap.{0} P)) = ⊤ :=
  iSup_range_gridChainNerveMap_eq_top 1 1

example : (⨆ P : GridMaximalChain 0 2,
    Subcomplex.range (gridChainNerveMap.{0} P)) = ⊤ :=
  iSup_range_gridChainNerveMap_eq_top 0 2

example : (⨆ P : GridMaximalChain 2 0,
    Subcomplex.range (gridChainNerveMap.{0} P)) = ⊤ :=
  iSup_range_gridChainNerveMap_eq_top 2 0

end
end LeanFormalizations.Quasicategories.GridChainNerveCoverTests
