module

public import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
public import LeanFormalizations.Quasicategories.FirstOuterHornFilling
public import LeanFormalizations.Quasicategories.LastOuterHornFilling

import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty

/-!
# Relative special outer horns in all positive dimensions

Riehl–Verity, *Elements of ∞-Category Theory*, Proposition 1.1.18,
[PDF p. 23 / printed p. 9](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=23).
The two higher-dimensional results are the existing relative horn fillers.
In dimension one, factor the prescribed one-horn and invertible base edge
through the equivalence cores and lift along their actual Kan fibration.
The resulting ambient edge is invertible and has both prescribed equalities.
-/

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private def oneHornPointIso (i : Fin 2) :
    (Δ[0] : SSet.{u}) ≅ (Λ[1, i] : SSet.{u}) := by
  have hrev : i.rev ≠ i := by fin_cases i <;> decide
  have hhorn : horn.{u} 1 i = stdSimplex.face {i.rev}ᶜ := by
    apply le_antisymm _ (face_le_horn i.rev i hrev)
    rw [horn_eq_iSup]
    apply iSup_le
    rintro ⟨j, hj⟩
    have hj' : j = i.rev := by
      revert j
      fin_cases i <;> decide
    subst j
    exact le_rfl
  exact stdSimplex.faceSingletonComplIso i.rev ≪≫ Subcomplex.eqToIso hhorn.symm

/-- Both dimension-one outer horns lift over a prescribed invertible edge,
with no condition on the horn vertex. The lifted edge is itself invertible. -/
theorem exists_isofibration_oneHornLift_of_invStruct
    {X Y : SSet.{u}} [Y.Quasicategory] (q : X ⟶ Y)
    (hq : quasicategoryIsofibrations q) (i : Fin 2)
    {a : (Λ[1, i] : SSet.{u}) ⟶ X} {b : (Δ[1] : SSet.{u}) ⟶ Y}
    (sq : CommSq a (horn 1 i).ι q b)
    (hb : Nonempty (Edge.mk' (yonedaEquiv b)).InvStruct) :
    ∃ l : (Δ[1] : SSet.{u}) ⟶ X,
      (horn 1 i).ι ≫ l = a ∧ l ≫ q = b ∧
        Nonempty (Edge.mk' (yonedaEquiv l)).InvStruct := by
  let e := oneHornPointIso.{u} i
  let : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  let : (Δ[0] : SSet.{u}).KanComplex := (isFibrant_iff _).2 inferInstance
  let pointFactor := equivalenceCoreLiftEquiv (Δ[0] : SSet.{u}) X
  let a₀ := pointFactor.symm (e.hom ≫ a)
  let ac := e.inv ≫ a₀
  have ha₀ : a₀ ≫ (equivalenceCore X).ι = e.hom ≫ a :=
    pointFactor.apply_symm_apply _
  have ha : ac ≫ (equivalenceCore X).ι = a :=
    calc
      ac ≫ (equivalenceCore X).ι =
          e.inv ≫ (a₀ ≫ (equivalenceCore X).ι) := Category.assoc _ _ _
      _ = e.inv ≫ (e.hom ≫ a) := congrArg (e.inv ≫ ·) ha₀
      _ = a := e.inv_hom_id_assoc _
  let bc : (Δ[1] : SSet.{u}) ⟶ (equivalenceCore Y : SSet.{u}) :=
    yonedaEquiv.symm ⟨yonedaEquiv b, edge_mem_equivalenceCore_iff.mpr hb⟩
  have hbc : yonedaEquiv bc =
      ⟨yonedaEquiv b, edge_mem_equivalenceCore_iff.mpr hb⟩ :=
    Equiv.apply_symm_apply _ _
  have hb₀ : bc ≫ (equivalenceCore Y).ι = b := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, hbc]
    rfl
  let sqc : CommSq ac (horn 1 i).ι (equivalenceCoreMap q) bc := ⟨by
    apply (cancel_mono (equivalenceCore Y).ι).1
    calc
      (ac ≫ equivalenceCoreMap q) ≫ (equivalenceCore Y).ι =
          (ac ≫ (equivalenceCore X).ι) ≫ q := by
            rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc]
      _ = a ≫ q := by rw [ha]
      _ = (horn 1 i).ι ≫ b := sq.w
      _ = ((horn 1 i).ι ≫ bc) ≫ (equivalenceCore Y).ι := by
        rw [Category.assoc, hb₀]⟩
  let : Fibration (equivalenceCoreMap q) :=
    fibration_equivalenceCoreMap_of_quasicategoryIsofibrations q hq
  refine ⟨sqc.lift ≫ (equivalenceCore X).ι, ?_, ?_, ?_⟩
  · rw [← Category.assoc, sqc.fac_left, ha]
  · rw [Category.assoc, ← equivalenceCoreMap_ι, ← Category.assoc,
      sqc.fac_right, hb₀]
  · rw [SSet.yonedaEquiv_comp]
    exact edge_mem_equivalenceCore_iff.mp (yonedaEquiv sqc.lift).2

/-- The first outer horn of dimension at least two, for an isofibration,
with an invertible distinguished source edge. -/
theorem hasLift_isofibration_firstOuterHorn_of_invStruct
    {X Y : SSet.{u}} [Y.Quasicategory] (q : X ⟶ Y)
    (hq : quasicategoryIsofibrations q) (n : ℕ)
    {a : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X}
    {b : (Δ[0 + n + 2] : SSet.{u}) ⟶ Y}
    (sq : CommSq a (horn (0 + n + 2) 0).ι q b)
    (ha : Nonempty (Edge.mk' (yonedaEquiv (firstOuterHornInitialEdge n ≫ a))).InvStruct) :
    sq.HasLift := by
  let : InnerFibration q := ((quasicategoryIsofibrations_iff q).1 hq).1
  exact hasLift_firstOuterHorn_of_invStruct q n sq ha

/-- The last outer horn of dimension at least two, for an isofibration,
with an invertible distinguished source edge. -/
theorem hasLift_isofibration_lastOuterHorn_of_invStruct
    {X Y : SSet.{u}} [Y.Quasicategory] (q : X ⟶ Y)
    (hq : quasicategoryIsofibrations q) (n : ℕ)
    {a : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ X}
    {b : (Δ[0 + n + 2] : SSet.{u}) ⟶ Y}
    (sq : CommSq a (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι q b)
    (ha : Nonempty (Edge.mk' (yonedaEquiv (lastOuterHornFinalEdge n ≫ a))).InvStruct) :
    sq.HasLift := by
  let : InnerFibration q := ((quasicategoryIsofibrations_iff q).1 hq).1
  exact hasLift_lastOuterHorn_of_invStruct q n sq ha

end LeanFormalizations.Quasicategories
