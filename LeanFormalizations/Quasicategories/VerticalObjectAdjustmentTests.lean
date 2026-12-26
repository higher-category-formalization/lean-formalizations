module

import LeanFormalizations.Quasicategories.VerticalObjectAdjustment
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory EnrichedCategory MorphismProperty HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.VerticalObjectAdjustmentTests

open SimplicialComponents SimplicialLocalFibration SimplicialCategoryGenerators RightMappingComparison VerticalObjectAdjustment
attribute [local instance] enrichedFunctorCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev U₀ := (𝟙_ SSet.{0})
private theorem unitKan : U₀.KanComplex := by
  apply (isFibrant_iff _).2
  let e : U₀ ≅ ⊤_ SSet.{0} := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso terminalIsTerminal
  rw [show terminal.from U₀ = e.hom from terminal.hom_ext _ _]; infer_instance

private def act {I J : Type} (f : I → J) : EnrichedFunctor SSet.{0} (unitHoms I) (unitHoms J) where
  obj := f
  map _ _ := 𝟙 U₀
  map_id _ := rfl
  map_comp _ _ _ := rfl

private theorem unitIso {T : Type} (x y : unitHoms T) : IsIso (homMk (x := x) (y := y) PUnit.unit) :=
  ⟨⟨homMk (x := y) (y := x) PUnit.unit,
    (homMk_comp (x := x) (y := y) (z := x) PUnit.unit PUnit.unit).trans (homMk_id x),
    (homMk_comp (x := y) (y := x) (z := y) PUnit.unit PUnit.unit).trans (homMk_id y)⟩⟩

private abbrev U := act (fun b : Bool ↦ (b, false))
private abbrev P := act (Prod.fst : Bool × Bool → Bool)
private abbrev b : unitHoms (Bool × Bool) := (true, true)
private abbrev x : unitHoms Bool := false
private abbrev e : Vtx (U.obj x) b := PUnit.unit
private instance : IsIso (homMk e) := unitIso _ _

private theorem localComposite : IsLocalFibration (U.comp SSet P) := by
  apply (isLocalFibration_iff _).2
  refine ⟨fun _ _ ↦ inferInstanceAs (Fibration (𝟙 U₀)), ?_⟩
  intro s t a ha
  exact ⟨t, rfl, a, ha, rfl⟩

-- The given comparison projects from false to true. The replacement has to
-- change the source object; its image (true,false) is not the target (true,true).
example : Nonempty (Adjustment U P e) ∧ ∀ q : Adjustment U P e,
    q.obj ≠ x ∧ U.obj q.obj ≠ b ∧ P.obj (U.obj q.obj) = P.obj b := by
  refine ⟨exists_adjustment U P localComposite (fun _ _ ↦ inferInstanceAs (Fibration (𝟙 U₀)))
    (fun _ _ ↦ unitKan) (fun _ _ ↦ unitKan) e, fun q ↦ ?_⟩
  have h : (q.obj : Bool) = true := q.over
  exact ⟨fun he ↦ Bool.false_ne_true (he.symm.trans h), fun he ↦ Bool.false_ne_true (congrArg Prod.snd he), q.over⟩

private abbrev omitted := act (fun _ : Unit ↦ false)
private abbrev idPair := act (id : Bool → Bool)
private abbrev old : unitHoms Unit := ()
private abbrev target : unitHoms Bool := true
private abbrev other : Vtx (omitted.obj old) target := PUnit.unit

-- All hom maps are identities and the omitted target is isomorphic to an image.
-- Even so, no putative adjustment can project to its specified object on the nose.
example : (∀ x y, Fibration ((omitted.comp SSet idPair).map x y)) ∧
    (componentFunctor omitted).EssSurj ∧ IsIso (homMk other) ∧ ¬ Nonempty (Adjustment omitted idPair other) := by
  refine ⟨fun _ _ ↦ inferInstanceAs (Fibration (𝟙 U₀)), ⟨fun y ↦ ?_⟩, unitIso _ _, ?_⟩
  · let : IsIso (homMk (x := omitted.obj old) (y := (show unitHoms Bool from y)) PUnit.unit) := unitIso _ _
    exact ⟨of old, ⟨asIso (homMk (x := omitted.obj old) (y := (show unitHoms Bool from y)) PUnit.unit)⟩⟩
  · rintro ⟨q⟩; exact Bool.false_ne_true q.over

section NonStrict

-- On the coherent walking isomorphism, multiply vertices by Boolean disjunction.
-- The absorbing vertex represents an equivalence, but has no strict right inverse.
private abbrev J := coherentIso.{0}
private def joinBool : J ⊗ J ⟶ J where
  app _ := TypeCat.ofHom fun ab ↦ Codiscrete.functor fun j ↦ ULift.up
    ((ab.1.obj j).as.down || (ab.2.obj j).as.down)
  naturality _ _ _ := rfl

private def mon : SCat.{0} := @EnrichedCat.of SSet.{0} _ _ Unit
  { Hom := fun _ _ ↦ J
    id := fun _ ↦ SSet.const coherentIso.x₀
    comp := fun _ _ _ ↦ joinBool
    id_comp := by
      intro _ _; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    comp_id := by
      intro _ _; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
      refine CategoryTheory.Functor.ext (fun j ↦ WalkingIso.equivBool.injective ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      exact Bool.or_false _
    assoc := by
      intro _ _ _ _; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a,b,c⟩
      refine CategoryTheory.Functor.ext (fun j ↦ WalkingIso.equivBool.injective ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      exact Bool.or_assoc _ _ _ }

private abbrev star : mon := ()
private def forget : EnrichedFunctor SSet.{0} mon pointShape where
  obj _ := PUnit.unit
  map _ _ := CartesianMonoidalCategory.toUnit _
  map_id _ := CartesianMonoidalCategory.toUnit_unique ..
  map_comp _ _ _ := CartesianMonoidalCategory.toUnit_unique ..

private theorem kanJ : J.KanComplex := (isFibrant_iff _).2 <| (modelCategoryQuillen.fibration_iff _).2
  ((antitone_rlp modelCategoryQuillen.J_le_monomorphisms _) coherentIso.rlp_terminal_from)
private theorem fibForget (a b : mon) : Fibration (forget.map a b) := by
  let : Fibration (terminal.from J) := (isFibrant_iff J).1 kanJ
  let e : (⊤_ SSet.{0}) ≅ U₀ := terminalIsTerminal.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  rw [show forget.map a b = terminal.from J ≫ e.hom from CartesianMonoidalCategory.toUnit_unique ..]
  infer_instance

private abbrev absorbing : Vtx star star := coherentIso.x₁
private abbrev neutral : Vtx star star := coherentIso.x₀
private instance : IsIso (homMk neutral) := (homMk_id star).symm ▸ inferInstanceAs (IsIso (𝟙 (of star)))
private instance : IsIso (homMk absorbing) :=
  (show homMk neutral = homMk absorbing from π₀.sound coherentIso.hom) ▸ inferInstanceAs (IsIso (homMk neutral))

example : (∀ l : Vtx star star, mul absorbing l ≠ neutral) ∧
    ∃ l : Vtx star star, IsIso (homMk l) ∧ (forget.map star star).app _ l = unitAlong rfl ∧
      ∃ γ : Edge (mul absorbing l) neutral, (forget.map star star).app _ γ.edge =
        (forget.obj star ⟶[SSet] forget.obj star).σ 0 ((forget.map star star).app _ neutral) := by
  refine ⟨fun l eq ↦ ?_, verticalFactor forget (fun _ _ ↦ kanJ) (fun _ _ ↦ unitKan) fibForget
    absorbing neutral rfl rfl⟩
  exact (by decide : true ≠ false) (congrArg (fun v : J _⦋0⦌ ↦ (v.obj 0).as.down) eq)

end NonStrict

end
end LeanFormalizations.Quasicategories.VerticalObjectAdjustmentTests
