module

public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalRelativeRestriction
public import LeanFormalizations.CompleteSegalSpaces.RelativeHorizontalRestrictionBaseChange

import LeanFormalizations.CompleteSegalSpaces.ReedyCotensor
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveRowZero
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.Order.Fin.Basic

/-!
# Pullbacks of complete Segal spaces

The relative horizontal restriction square carries an ambient pullback
to a pullback. Thus the right lifting conditions for the Reedy, Segal and
Rezk tests transport to the base-changed map. Composing with the first
projection of the relative target transfers the absolute tests to the
pullback object. This gives the pullback closure used in Riehl–Verity,
*Elements of ∞-Category Theory*, Definition 1.2.1, E.1.3 and E.2.2.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.CompleteSegalSpaces

variable {P X Z Y : BisimplicialSet.{u}} {a : P ⟶ X} {p : P ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}

private theorem relativeHorizontalRestriction_rlp_of_isPullback
    (J : MorphismProperty SSet.{u}) (h : IsPullback a p f g)
    {K L : SSet.{u}} (i : K ⟶ L) (hf : J.rlp (relativeHorizontalRestriction f i)) :
    J.rlp (relativeHorizontalRestriction p i) :=
  J.rlp.of_isPullback (isPullback_relativeHorizontalRestriction_of_isPullback h i) hf

/-- Base change in simplicial spaces preserves Reedy fibrations. -/
theorem isReedyFibration_of_isPullback (h : IsPullback a p f g)
    (hf : IsReedyFibration f) : IsReedyFibration p := by
  apply (isReedyFibration_iff_relativeHorizontalRestriction_mono p).2
  intro K L i _
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  exact relativeHorizontalRestriction_rlp_of_isPullback _ h i
    ((SSet.modelCategoryQuillen.fibration_iff _).1
      ((isReedyFibration_iff_relativeHorizontalRestriction_mono f).1 hf i))

set_option backward.isDefEq.respectTransparency false in
/-- Lifting for the relative restriction and the target's absolute
restriction gives lifting for the source's absolute restriction. -/
theorem horizontalRestriction_rlp_of_relative
    (J : MorphismProperty SSet.{u}) {K L : SSet.{u}} (i : K ⟶ L)
    (hf : J.rlp (relativeHorizontalRestriction f i)) (hY : J.rlp (horizontalRestriction Y i)) :
    J.rlp (horizontalRestriction X i) := by
  have hπ : J.rlp (pullback.fst (horizontalWeightedLimitMap f K) (horizontalRestriction Y i)) :=
    J.rlp.of_isPullback
      (IsPullback.of_hasPullback (horizontalWeightedLimitMap f K) (horizontalRestriction Y i)).flip hY
  have hComp := J.rlp.comp_mem _ _ hf hπ
  rwa [relativeHorizontalRestriction_fst] at hComp

private theorem horizontalRestriction_rlp_of_isPullback
    (J : MorphismProperty SSet.{u}) (h : IsPullback a p f g)
    {K L : SSet.{u}} (i : K ⟶ L) (hf : J.rlp (relativeHorizontalRestriction f i))
    (hZ : J.rlp (horizontalRestriction Z i)) :
    J.rlp (horizontalRestriction P i) :=
  horizontalRestriction_rlp_of_relative J i
    (relativeHorizontalRestriction_rlp_of_isPullback J h i hf) hZ

/-- A Reedy fibration over a Reedy-fibrant space has a Reedy-fibrant domain. -/
theorem isReedyFibrant_of_isReedyFibration
    (hf : IsReedyFibration f) (hY : IsReedyFibrant Y) : IsReedyFibrant X := by
  intro n
  have hR := horizontalRestriction_rlp_of_relative _ (SSet.boundary n).ι
    ((SSet.modelCategoryQuillen.fibration_iff _).1
      ((isReedyFibration_iff_relativeHorizontalRestriction_mono f).1 hf _))
    ((SSet.modelCategoryQuillen.fibration_iff _).1
      (horizontalRestriction_fibration_of_isReedyFibrant hY _))
  let : Fibration (horizontalRestriction X (SSet.boundary n).ι) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 hR
  change Fibration ((horizontalWeightedLimitStdSimplex X n).inv ≫
    horizontalRestriction X (SSet.boundary n).ι)
  infer_instance

/-- A Reedy fibration pulled back to a Reedy-fibrant base has a Reedy-fibrant domain. -/
theorem isReedyFibrant_of_isPullback (h : IsPullback a p f g)
    (hf : IsReedyFibration f) (hZ : IsReedyFibrant Z) : IsReedyFibrant P :=
  isReedyFibrant_of_isReedyFibration (isReedyFibration_of_isPullback h hf) hZ

/-- Pulling a Reedy fibration between Segal spaces back to a Segal
space gives a Segal space. -/
theorem isSegalSpace_of_isPullback (h : IsPullback a p f g)
    (hf : IsReedyFibration f) (hX : IsSegalSpace X) (hY : IsSegalSpace Y)
    (hZ : IsSegalSpace Z) : IsSegalSpace P := by
  refine ⟨isReedyFibrant_of_isPullback h hf hZ.1, ?_⟩
  intro n i h₀ h₁
  rw [← SSet.rlp_monomorphisms]
  apply horizontalRestriction_rlp_of_isPullback _ h _
  · exact relativeHorizontalRestriction_innerHorn_rlp_monomorphisms hf hX hY n i h₀ h₁
  · rw [SSet.rlp_monomorphisms]
    exact hZ.2 n i h₀ h₁

/-- Pulling a Reedy fibration between complete Segal spaces back to a
complete Segal space gives a complete Segal space. -/
theorem isCompleteSegalSpaceSpec_of_isPullback (h : IsPullback a p f g)
    (hf : IsReedyFibration f) (hX : IsCompleteSegalSpaceSpec X)
    (hY : IsCompleteSegalSpaceSpec Y) (hZ : IsCompleteSegalSpaceSpec Z) :
    IsCompleteSegalSpaceSpec P := by
  refine ⟨isSegalSpace_of_isPullback h hf hX.1 hY.1 hZ.1, ?_⟩
  change SSet.modelCategoryQuillen.I.rlp (horizontalRestriction P SSet.coherentIso.sourceInclusion)
  rw [← SSet.rlp_monomorphisms]
  apply horizontalRestriction_rlp_of_isPullback _ h _
  · exact relativeHorizontalRestriction_coherentSource_rlp_monomorphisms hf hX hY
  · rw [SSet.rlp_monomorphisms]
    exact hZ.2

-- A two-object groupoid factor gives distinct sections of a Reedy
-- fibration after pulling it back along the first edge of a two-simplex.
set_option backward.isDefEq.respectTransparency false in
example :
    let B := nerve (Fin 3)
    let C := nerve (Fin 2)
    let A := SSet.coherentIso.{0} ⨯ B
    let q : C ⟶ B := nerveMap (Fin.castSuccOrderEmb (n := 2)).monotone.functor
    let f := coherentNerve.map (Limits.prod.snd : A ⟶ B)
    let g := coherentNerve.map q
    let P := pullback f g
    let p := pullback.snd f g
    ¬ Mono p ∧ IsReedyFibration p ∧ IsCompleteSegalSpaceSpec P ∧
      Fibration (relativeMatchingMap p 1) ∧
      HasLiftingProperty (SSet.boundary 1).ι (horizontalRestriction P (SSet.horn 2 (1 : Fin 3)).ι) ∧
      HasLiftingProperty (SSet.boundary 1).ι (horizontalRestriction P SSet.coherentIso.sourceInclusion) := by
  intro B C A q f g P p
  let r : A ⟶ B := Limits.prod.snd
  have hr : SSet.quasicategoryIsofibrations r :=
    SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
      (SSet.quasicategoryIsofibrations_terminal_from SSet.coherentIso)
  let : SSet.InnerFibration r := ((SSet.quasicategoryIsofibrations_iff r).1 hr).1
  let : SSet.Quasicategory A := SSet.quasicategory_of_innerFibration r
  have hf := coherentNerve_isReedyFibration_of_quasicategoryIsofibrations hr
  have h := IsPullback.of_hasPullback f g
  have hp := isReedyFibration_of_isPullback h hf
  have hP := isCompleteSegalSpaceSpec_of_isPullback h hf
    (coherentNerve_completeSegal_conditions_of_quasicategory A)
    (coherentNerve_completeSegal_conditions_of_quasicategory B)
    (coherentNerve_completeSegal_conditions_of_quasicategory C)
  refine ⟨?_, hp, hP, hp 1,
    hP.1.2 0 1 (by decide) (by decide) _ (SSet.modelCategoryQuillen.boundary_ι_mem_I 1),
    hP.2 _ (SSet.modelCategoryQuillen.boundary_ι_mem_I 1)⟩
  intro hMono
  let u (v : SSet.coherentIso _⦋0⦌) : C ⟶ A := Limits.prod.lift (SSet.const v) q
  have hu (v : SSet.coherentIso _⦋0⦌) : coherentNerve.map (u v) ≫ f = 𝟙 _ ≫ g := by
    change coherentNerve.map (u v) ≫ coherentNerve.map r = 𝟙 _ ≫ coherentNerve.map q
    rw [← Functor.map_comp, Category.id_comp]
    simp [u, r]
  let s (v : SSet.coherentIso _⦋0⦌) := pullback.lift (coherentNerve.map (u v)) (𝟙 _) (hu v)
  have hs : s SSet.coherentIso.x₀ = s SSet.coherentIso.x₁ :=
    (cancel_mono p).1 (by simp [s, p])
  have hmap : coherentNerve.map (u SSet.coherentIso.x₀) =
      coherentNerve.map (u SSet.coherentIso.x₁) := by
    simpa only [s, pullback.lift_fst] using congrArg (· ≫ pullback.fst f g) hs
  let : coherentNerve.{0}.Faithful := Functor.Faithful.of_comp_iso coherentNerveCompRowZeroIso
  have hconst : (SSet.const SSet.coherentIso.x₀ : C ⟶ SSet.coherentIso) =
      SSet.const SSet.coherentIso.x₁ := by
    simpa only [u, Limits.prod.lift_fst] using
      congrArg (· ≫ (Limits.prod.fst : A ⟶ SSet.coherentIso)) (coherentNerve.map_injective hmap)
  let b : C _⦋0⦌ := nerveEquiv.symm (0 : Fin 2)
  exact Bool.false_ne_true (congrArg (fun z : SSet.coherentIso _⦋0⦌ =>
    CategoryTheory.WalkingIso.equivBool (z.obj 0))
    (ConcreteCategory.congr_hom (NatTrans.congr_app hconst (op ⦋0⦌)) b))

end LeanFormalizations.CompleteSegalSpaces
