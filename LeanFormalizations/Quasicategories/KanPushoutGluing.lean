module

public import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.KanPullbackCospans
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Gluing in the Kan homotopy category

A comparison of simplicial pushouts along monomorphisms is inverted by Kan
replacement if the three maps of the defining spans are inverted. Restriction
into a Kan complex sends the two pushouts to pullbacks along Kan fibrations.

This gives the gluing step of the [simplex attachment argument in HTT,
Proposition 2.2.2.7](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L303-L322)
for the Kan homotopy category. The comparison with geometric realization and
the hypotheses on the cosimplicial weight are separate questions.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- Kan replacement inverts a simplicial map exactly when restriction into
each Kan complex has a simplicial homotopy inverse. The domain and codomain
of the map can be arbitrary simplicial sets. -/
theorem isIso_toKanHomotopyCategory_map_iff_pre {A B : SSet.{u}} (f : A ⟶ B) :
    IsIso (toKanHomotopyCategory.map f) ↔ ∀ (Q : SSet.{u}) [Q.KanComplex],
      HasSimplicialHomotopyInverse ((pre f).app Q) := by
  constructor
  · intro hf Q _
    let : (kanReplacement.obj A).KanComplex := kanComplex_kanReplacement A
    let : (kanReplacement.obj B).KanComplex := kanComplex_kanReplacement B
    have hrep : categoricalEquivalences (kanReplacement.map f) :=
      (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr
        ((KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
          (X := replacementClassObj A) (Y := replacementClassObj B) _).mp hf)
    have unit (X : SSet.{u}) : categoricalEquivalences ((pre (kanReplacementUnit.app X)).app Q) :=
      categoricalEquivalence_of_rlp_monomorphisms
        ((anodyneExtensions_kanReplacementUnit X).rlp_pre (Q := Q))
    have w : f ≫ kanReplacementUnit.app B = kanReplacementUnit.app A ≫ kanReplacement.map f :=
      kanReplacementUnit.naturality f
    have square := congrArg (fun k ↦ (pre k).app Q) w
    simp only [pre_map, NatTrans.comp_app] at square
    apply (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mp
    apply categoricalEquivalences.of_precomp _ _ (unit B)
    rw [square]
    exact categoricalEquivalences.comp_mem _ _ ((categoricalEquivalences_iff_pre _).mp hrep Q)
      (unit A)
  · intro h
    exact (isIso_toKanHomotopyCategory_map_iff_kanTests f).mpr fun Q _ ↦
      bijective_hoIsoClasses_of_kanHomotopyInverse (h Q)

private theorem pre_square (Q : SSet.{u}) {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (w : f ≫ i = g ≫ j) :
    (pre i).app Q ≫ (pre f).app Q = (pre j).app Q ≫ (pre g).app Q := by
  simpa only [pre_map, NatTrans.comp_app] using congrArg (fun k ↦ (pre k).app Q) w

/-- A comparison of simplicial pushouts is inverted by Kan replacement
if its three span components are inverted and the first leg in each
span is monic. The other attaching maps and all vertical maps are arbitrary. -/
theorem isIso_toKanHomotopyCategory_map_of_isPushout
    {A B C D A' B' C' D' : SSet.{u}}
    {f : A ⟶ B} [Mono f] {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    {f' : A' ⟶ B'} [Mono f'] {g' : A' ⟶ C'} {i' : B' ⟶ D'} {j' : C' ⟶ D'}
    (h : IsPushout f g i j) (h' : IsPushout f' g' i' j')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (d : D ⟶ D')
    (wf : f ≫ b = a ≫ f') (wg : g ≫ c = a ≫ g')
    (wi : i ≫ d = b ≫ i') (wj : j ≫ d = c ≫ j')
    (ha : IsIso (toKanHomotopyCategory.map a)) (hb : IsIso (toKanHomotopyCategory.map b))
    (hc : IsIso (toKanHomotopyCategory.map c)) :
    IsIso (toKanHomotopyCategory.map d) := by
  apply (isIso_toKanHomotopyCategory_map_iff_pre d).mpr
  intro Q _
  let p := (pre f).app Q
  let t := (pre g).app Q
  let p' := (pre f').app Q
  let t' := (pre g').app Q
  let m := pullback.map p' t' p t ((pre b).app Q) ((pre c).app Q) ((pre a).app Q)
    (pre_square Q wf).symm (pre_square Q wg).symm
  have hm : HasSimplicialHomotopyInverse m :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
      _ _ _ (pre_square Q wg) (pre_square Q wf)
      ((isIso_toKanHomotopyCategory_map_iff_pre c).mp hc Q)
      ((isIso_toKanHomotopyCategory_map_iff_pre b).mp hb Q)
      ((isIso_toKanHomotopyCategory_map_iff_pre a).mp ha Q)
  -- Identify the map of chosen pullbacks with restriction along the given d.
  have r := isPullback_pre_of_isPushout h Q
  have r' := isPullback_pre_of_isPushout h' Q
  have w : (pre d).app Q ≫ r.isoPullback.hom = r'.isoPullback.hom ≫ m := by
    apply pullback.hom_ext
    · simpa [m, p, t, p', t'] using pre_square Q wi
    · simpa [m, p, t, p', t'] using pre_square Q wj
  let : Fibration (pullback.snd p t) := kanFibration_pullback_snd p t
  let : Fibration (pullback.snd p' t') := kanFibration_pullback_snd p' t'
  let : (pullback p t).KanComplex := isFibrant_of_fibration (pullback.snd p t)
  let : (pullback p' t').KanComplex := isFibrant_of_fibration (pullback.snd p' t')
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan,
    ← isIso_comp_right_iff _ (toKanHomotopyCategory.map r.isoPullback.hom),
    ← Functor.map_comp, w, Functor.map_comp, isIso_comp_left_iff,
    isIso_toKanHomotopyCategory_map_iff_of_kan]
  exact hm

/-- The induced map between the chosen pushouts is inverted by Kan
replacement for a pointwise inverted comparison of spans monic on the left. -/
theorem isIso_toKanHomotopyCategory_map_pushout_map {A B C A' B' C' : SSet.{u}}
    (f : A ⟶ B) [Mono f] (g : A ⟶ C) (f' : A' ⟶ B') [Mono f'] (g' : A' ⟶ C')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (wf : f ≫ b = a ≫ f') (wg : g ≫ c = a ≫ g')
    (ha : IsIso (toKanHomotopyCategory.map a)) (hb : IsIso (toKanHomotopyCategory.map b))
    (hc : IsIso (toKanHomotopyCategory.map c)) :
    IsIso (toKanHomotopyCategory.map (pushout.map f g f' g' b c a wf wg)) :=
  isIso_toKanHomotopyCategory_map_of_isPushout (.of_hasPushout f g) (.of_hasPushout f' g')
    a b c _ wf wg (by simp) (by simp) ha hb hc

end LeanFormalizations.Quasicategories
