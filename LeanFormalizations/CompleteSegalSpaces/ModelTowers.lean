module

public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalConicalTowers
public import LeanFormalizations.CompleteSegalSpaces.RowZeroIsofibrations
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Tower limits under zero row and coherent nerve

The full-subcategory inclusions create limits of countable isofibration
towers. The ambient right adjoints preserve their limits and the target
inclusions reflect them. This gives tower-limit preservation in the
model comparisons of Riehl–Verity, *Elements of ∞-Category Theory*,
Definition 1.2.1, E.1.1, E.1.3 and E.2.2.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- Restricted zero row preserves the limit of a countable complete
Segal tower with Reedy successor maps. -/
theorem rowZeroOnCompleteSegalSpaces_preservesLimitReedyTower
    (F : ℕᵒᵖ ⥤ CompleteSegalSpace.{u})
    (h : ∀ n, IsReedyFibration (F.map (homOfLE (Nat.le_succ n)).op).hom) :
    PreservesLimit F rowZeroOnCompleteSegalSpaces.{u} := by
  let I := ObjectProperty.ι IsCompleteSegalSpaceSpec.{u}
  let J := ObjectProperty.ι SSet.Quasicategory.{u}
  let := createsLimitReedyTower F h
  let : PreservesLimitsOfShape ℕᵒᵖ rowZero.{u} :=
    verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits.preservesLimitsOfShape
  let : PreservesLimit F (rowZeroOnCompleteSegalSpaces.{u} ⋙ J) := by
    change PreservesLimit F (I ⋙ rowZero.{u})
    infer_instance
  exact preservesLimit_of_reflects_of_preserves rowZeroOnCompleteSegalSpaces J

/-- Restricted coherent nerve preserves the limit of a countable
quasicategory tower with coherent-isofibration successor maps. -/
theorem coherentNerveOnQCat_preservesLimitIsofibrationTower (F : ℕᵒᵖ ⥤ SSet.QCat.{u})
    (h : ∀ n, SSet.quasicategoryIsofibrations (F.map (homOfLE (Nat.le_succ n)).op).hom) :
    PreservesLimit F coherentNerveOnQCat.{u} := by
  let I := ObjectProperty.ι SSet.Quasicategory.{u}
  let J := ObjectProperty.ι IsCompleteSegalSpaceSpec.{u}
  let := SSet.QCat.createsLimitIsofibrationTower F h
  let : PreservesLimitsOfShape ℕᵒᵖ coherentNerve.{u} :=
    coherentNerveAdjunction.rightAdjoint_preservesLimits.preservesLimitsOfShape
  let : PreservesLimit F (coherentNerveOnQCat.{u} ⋙ J) := by
    change PreservesLimit F (I ⋙ coherentNerve.{u})
    infer_instance
  exact preservesLimit_of_reflects_of_preserves coherentNerveOnQCat J

set_option backward.isDefEq.respectTransparency false in
/-- The two actual tower comparisons followed by recovery on the stages
agree with zero-row recovery on the chosen limit. -/
theorem coherentNerveOnQCatCompRowZeroIso_towerComparison (F : ℕᵒᵖ ⥤ SSet.QCat.{u})
    [HasLimit F] [HasLimit (F ⋙ coherentNerveOnQCat)]
    [HasLimit ((F ⋙ coherentNerveOnQCat) ⋙ rowZeroOnCompleteSegalSpaces)] :
    let N := coherentNerveOnQCat.{u}
    let R := rowZeroOnCompleteSegalSpaces.{u}
    let e := coherentNerveOnQCatCompRowZeroIso.{u}
    let recover : (F ⋙ N) ⋙ R ⟶ F :=
      { app j := e.hom.app (F.obj j)
        naturality _ _ f := e.hom.naturality (F.map f) }
    R.map (limit.post F N) ≫ limit.post (F ⋙ N) R ≫ limMap recover =
      e.hom.app (limit F) := by
  intro N R e recover
  apply limit.hom_ext
  intro j
  rw [Category.assoc, Category.assoc, limMap_π, limit.post_π_assoc,
    ← R.map_comp_assoc, limit.post_π]
  exact e.hom.naturality (limit.π F j)

private theorem exampleProductProjection_isofibration (A B : SSet.QCat.{0}) :
    SSet.quasicategoryIsofibrations (prod.snd : A.obj ⨯ B.obj ⟶ B.obj) :=
  let : SSet.Quasicategory A.obj := A.property
  SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
    (SSet.quasicategoryIsofibrations_terminal_from A.obj)

private noncomputable def exampleProduct (A B : SSet.QCat.{0}) : SSet.QCat.{0} :=
  let p : A.obj ⨯ B.obj ⟶ B.obj := prod.snd
  let : SSet.Quasicategory B.obj := B.property
  let : SSet.InnerFibration p :=
    ((SSet.quasicategoryIsofibrations_iff p).1 (exampleProductProjection_isofibration A B)).1
  ⟨_, SSet.quasicategory_of_innerFibration p⟩

private def exampleSide : SSet.QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩

private noncomputable def exampleStage : ℕ → SSet.QCat.{0}
  | 0 => ⟨nerve (Fin 3), inferInstance⟩
  | n + 1 => exampleProduct exampleSide (exampleStage n)

private noncomputable def exampleTransition (n : ℕ) : exampleStage (n + 1) ⟶ exampleStage n :=
  ObjectProperty.homMk prod.snd

private noncomputable def exampleTower : ℕᵒᵖ ⥤ SSet.QCat.{0} :=
  (Functor.ofSequence (X := fun n ↦ op (exampleStage n))
    (fun n ↦ (exampleTransition n).op)).leftOp

-- Every successor forgets a walking-arrow factor over a directed
-- two-simplex. Test both comparison isomorphisms at every stage.
set_option backward.isDefEq.respectTransparency false in
example :
    let N := coherentNerveOnQCat.{0}
    let R := rowZeroOnCompleteSegalSpaces.{0}
    let e := coherentNerveOnQCatCompRowZeroIso.{0}
    let recover : (exampleTower ⋙ N) ⋙ R ⟶ exampleTower :=
      { app j := e.hom.app (exampleTower.obj j)
        naturality _ _ f := e.hom.naturality (exampleTower.map f) }
    ∃ h₀ : HasLimit exampleTower, ∃ h₁ : HasLimit (exampleTower ⋙ N),
      ∃ h₂ : HasLimit ((exampleTower ⋙ N) ⋙ R),
        letI := h₀
        letI := h₁
        letI := h₂
        IsIso (limit.post exampleTower N) ∧ IsIso (limit.post (exampleTower ⋙ N) R) ∧
          (∀ n, limit.post exampleTower N ≫ limit.π (exampleTower ⋙ N) (op n) =
            N.map (limit.π exampleTower (op n))) ∧
          (∀ n, limit.post (exampleTower ⋙ N) R ≫ limit.π ((exampleTower ⋙ N) ⋙ R) (op n) =
            R.map (limit.π (exampleTower ⋙ N) (op n))) ∧
          R.map (limit.post exampleTower N) ≫ limit.post (exampleTower ⋙ N) R ≫ limMap recover =
            e.hom.app (limit exampleTower) := by
  intro N R e recover
  have h (n : ℕ) : SSet.quasicategoryIsofibrations
      (exampleTower.map (homOfLE (Nat.le_succ n)).op).hom := by
    change SSet.quasicategoryIsofibrations
      (((Functor.ofSequence (fun m ↦ (exampleTransition m).op)).map (homOfLE (Nat.le_succ n))).unop).hom
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact exampleProductProjection_isofibration exampleSide (exampleStage n)
  have hN (n : ℕ) : IsReedyFibration ((exampleTower ⋙ N).map (homOfLE (Nat.le_succ n)).op).hom := by
    let : SSet.Quasicategory (exampleTower.obj (op n)).obj := (exampleTower.obj (op n)).property
    change IsReedyFibration (coherentNerve.map (exampleTower.map (homOfLE (Nat.le_succ n)).op).hom)
    exact coherentNerve_isReedyFibration_of_quasicategoryIsofibrations (h n)
  have hRN (n : ℕ) : SSet.quasicategoryIsofibrations
      (((exampleTower ⋙ N) ⋙ R).map (homOfLE (Nat.le_succ n)).op).hom :=
    rowZeroOnCompleteSegalSpaces_map_quasicategoryIsofibrations _ (hN n)
  let I := ObjectProperty.ι SSet.Quasicategory.{0}
  let J := ObjectProperty.ι IsCompleteSegalSpaceSpec.{0}
  let := SSet.QCat.createsLimitIsofibrationTower exampleTower h
  let := createsLimitReedyTower (exampleTower ⋙ N) hN
  let := SSet.QCat.createsLimitIsofibrationTower ((exampleTower ⋙ N) ⋙ R) hRN
  let h₀ : HasLimit exampleTower := hasLimit_of_created exampleTower I
  let h₁ : HasLimit (exampleTower ⋙ N) := hasLimit_of_created (exampleTower ⋙ N) J
  let h₂ : HasLimit ((exampleTower ⋙ N) ⋙ R) := hasLimit_of_created ((exampleTower ⋙ N) ⋙ R) I
  let : HasLimit exampleTower := h₀
  let : HasLimit (exampleTower ⋙ N) := h₁
  let : HasLimit ((exampleTower ⋙ N) ⋙ R) := h₂
  let : PreservesLimit exampleTower N :=
    coherentNerveOnQCat_preservesLimitIsofibrationTower exampleTower h
  let : PreservesLimit (exampleTower ⋙ N) R :=
    rowZeroOnCompleteSegalSpaces_preservesLimitReedyTower (exampleTower ⋙ N) hN
  exact ⟨h₀, h₁, h₂, inferInstance, inferInstance,
    fun n ↦ limit.post_π _ _ (op n), fun n ↦ limit.post_π _ _ (op n),
    coherentNerveOnQCatCompRowZeroIso_towerComparison exampleTower⟩

end LeanFormalizations.CompleteSegalSpaces
