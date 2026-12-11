module

public import LeanFormalizations.InfinityCosmos.Basic
public import LeanFormalizations.InfinityCosmos.QuasicategoryConicalLimits
public import LeanFormalizations.InfinityCosmos.QuasicategoryCotensor

import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# The quasicategory ∞-cosmos

The native simplicial enrichment of quasicategories, the conical
limits and the ordinary simplicial exponential cotensors give the
∞-cosmos in Riehl–Verity, *Elements of ∞-Category Theory*, Proposition 1.2.10.
The evaluation equations identify the universal Leibniz map with the
actual internal-hom pullback comparison.
-/

@[expose] public section

open CategoryTheory Enriched Functor Limits MorphismProperty Opposite
open MonoidalCategory MonoidalClosed SimplicialCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.InfinityCosmos.SimplicialCotensor

set_option backward.isDefEq.respectTransparency false in
private theorem nativeSSetWhiskerRight_pre {X Y Z : SSet.{u}} (f : X ⟶ Y) :
    eHomWhiskerRight SSet.{u} f Z = (pre f).app Z := by
  apply uncurry_injective
  rw [uncurry_pre]
  ext n x
  rcases x with ⟨y, φ⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Universal weight restriction on quasicategory cotensors is the
actual simplicial precomposition map. -/
theorem quasicategory_restrict {K L : SSet.{u}} (i : K ⟶ L) (A : SSet.QCat.{u}) :
    (quasicategory L A).restrict (quasicategory K A) i =
      ObjectProperty.homMk (X := (quasicategory L A).obj) (Y := (quasicategory K A).obj)
        ((pre i).app A.obj) := by
  apply ((quasicategory K A).homEquiv _).injective
  simp only [homEquiv_apply, eval_restrict]
  change i ≫ exponentialCotensorEval L A.obj =
    exponentialCotensorEval K A.obj ≫ eHomWhiskerRight SSet.{u} ((pre i).app A.obj) A.obj
  rw [nativeSSetWhiskerRight_pre]
  symm
  apply uncurry_injective
  rw [exponentialCotensorEval, exponentialCotensorEval, uncurry_pre_app, uncurry_curry,
    uncurry_natural_left, uncurry_curry]
  rw [BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right_assoc,
    id_tensor_pre_app_comp_ev]

set_option backward.isDefEq.respectTransparency false in
/-- Universal postcomposition on quasicategory cotensors is the
actual simplicial internal-hom map. -/
theorem quasicategory_postcompose (K : SSet.{u}) {X Y : SSet.QCat.{u}} (f : X ⟶ Y) :
    (quasicategory K X).postcompose (quasicategory K Y) f =
      ObjectProperty.homMk (X := (quasicategory K X).obj) (Y := (quasicategory K Y).obj)
        ((ihom K).map f.hom) := by
  apply ((quasicategory K Y).homEquiv _).injective
  simp only [homEquiv_apply, eval_postcompose]
  change exponentialCotensorEval K X.obj ≫ eHomWhiskerLeft SSet.{u} ((ihom K).obj X.obj) f.hom =
    exponentialCotensorEval K Y.obj ≫ eHomWhiskerRight SSet.{u} ((ihom K).map f.hom) Y.obj
  have hl : eHomWhiskerLeft SSet.{u} ((ihom K).obj X.obj) f.hom =
      (ihom ((ihom K).obj X.obj)).map f.hom :=
      by
        ext n φ
        apply Functor.functorHom_ext
        intro d α
        ext x
        rfl
  rw [hl, nativeSSetWhiskerRight_pre]
  symm
  apply uncurry_injective
  rw [exponentialCotensorEval, exponentialCotensorEval, uncurry_pre_app,
    uncurry_natural_right, uncurry_curry, uncurry_curry, BraidedCategory.braiding_naturality_left_assoc]
  exact congrArg (fun q ↦ (β_ ((ihom K).obj X.obj) K).hom ≫ q) ((ihom.ev K).naturality f.hom)

end LeanFormalizations.InfinityCosmos.SimplicialCotensor


namespace LeanFormalizations
open SSet InfinityCosmos

set_option backward.isDefEq.respectTransparency false in
private theorem qCatIsofibration_ihom_map (K : SSet.{u})
    {E B : SSet.{u}} {f : E ⟶ B} [Quasicategory B] (hf : quasicategoryIsofibrations f) :
    quasicategoryIsofibrations ((ihom K).map f) :=
  Quasicategories.quasicategoryIsofibrations_leibnizCotensor hf
    (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom (initial.to K) f initialIsInitial)

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition on the chosen quasicategory cotensors preserves isofibrations. -/
theorem quasicategorySimplicialCotensor_map_isIsofibration (K : SSet.{u})
    {X Y : QCat.{u}} {f : X ⟶ Y} (hf : quasicategoryIsofibrations f.hom) :
    quasicategoryIsofibrations ((SimplicialCotensor.quasicategory K X).postcompose
      (SimplicialCotensor.quasicategory K Y) f).hom := by
  rw [SimplicialCotensor.quasicategory_postcompose]
  let : Quasicategory Y.obj := Y.property
  exact qCatIsofibration_ihom_map K hf

set_option backward.isDefEq.respectTransparency false in
/-- The universal quasicategory Leibniz cospan has a conical pullback. -/
theorem quasicategorySimplicialCotensor_hasConicalLeibnizPullback {K L : SSet.{u}}
    (i : K ⟶ L) {X Y : QCat.{u}} {f : X ⟶ Y} (hf : quasicategoryIsofibrations f.hom) :
    HasConicalPullback SSet.{u}
      ((SimplicialCotensor.quasicategory K X).postcompose (SimplicialCotensor.quasicategory K Y) f)
      ((SimplicialCotensor.quasicategory L Y).restrict (SimplicialCotensor.quasicategory K Y) i) :=
  QCat.hasConicalPullbackOfIsofibration _ _ (quasicategorySimplicialCotensor_map_isIsofibration K hf)

set_option backward.isDefEq.respectTransparency false in
/-- The actual universal Leibniz map on quasicategories is an isofibration. -/
theorem quasicategorySimplicialCotensor_leibniz_isIsofibration {K L : SSet.{u}}
    (i : K ⟶ L) [Mono i] {X Y : QCat.{u}} {f : X ⟶ Y} (hf : quasicategoryIsofibrations f.hom) :
    let S := SimplicialCotensor.quasicategory L X
    let T := SimplicialCotensor.quasicategory K X
    let U := SimplicialCotensor.quasicategory L Y
    let V := SimplicialCotensor.quasicategory K Y
    letI : HasPullback (T.postcompose V f) (U.restrict V i) :=
      (quasicategorySimplicialCotensor_hasConicalLeibnizPullback i hf).toHasLimit
    quasicategoryIsofibrations (S.leibnizMap T U V i f).hom := by
  intro S T U V
  let a := T.postcompose V f
  let b := U.restrict V i
  let I : QCat.{u} ⥤ SSet.{u} := ObjectProperty.ι Quasicategory
  let : HasPullback a b := (quasicategorySimplicialCotensor_hasConicalLeibnizPullback i hf).toHasLimit
  let : CreatesLimit (cospan a b) I := QCat.createsPullbackOfIsofibration a b
      (quasicategorySimplicialCotensor_map_isIsofibration K hf)
  let : HasLimit (cospan a b ⋙ I) := hasLimit_of_iso (cospanCompIso I a b).symm
  have ha : I.map a = (ihom K).map f.hom :=
    congrArg (fun g => I.map g) (SimplicialCotensor.quasicategory_postcompose K f)
  have hb : I.map b = (pre i).app Y.obj :=
    congrArg (fun g => I.map g) (SimplicialCotensor.quasicategory_restrict i Y)
  let P : MonoidalClosed.internalHom.PullbackObjObj i f.hom :=
    { pt := I.obj (pullback a b)
      fst := I.map (pullback.fst a b)
      snd := I.map (pullback.snd a b)
      isPullback := by
        change IsPullback (I.map (pullback.fst a b)) (I.map (pullback.snd a b))
          ((ihom K).map f.hom) ((pre i).app Y.obj)
        rw [← ha, ← hb]
        exact I.map_isPullback (IsPullback.of_hasPullback a b)
      π := I.map (S.leibnizMap T U V i f)
      π_fst := by
        change I.map (S.leibnizMap T U V i f) ≫ I.map (pullback.fst a b) = (pre i).app X.obj
        rw [← I.map_comp, SimplicialCotensor.leibnizMap, pullback.lift_fst]
        exact congrArg (fun g => I.map g) (SimplicialCotensor.quasicategory_restrict i X)
      π_snd := by
        change I.map (S.leibnizMap T U V i f) ≫ I.map (pullback.snd a b) = (ihom L).map f.hom
        rw [← I.map_comp, SimplicialCotensor.leibnizMap, pullback.lift_snd]
        exact congrArg (fun g => I.map g) (SimplicialCotensor.quasicategory_postcompose L f) }
  let : Quasicategory Y.obj := Y.property
  exact Quasicategories.quasicategoryIsofibrations_leibnizCotensor hf P

set_option backward.isDefEq.respectTransparency false in
/-- The native quasicategory ∞-cosmos with the coherent isofibration class. -/
noncomputable def quasicategoryInfinityCosmos : InfinityCosmos QCat.{u} where
  isofibrations _ _ f := quasicategoryIsofibrations f.hom
  functorSpaceQuasicategory A B := by
    let : Quasicategory B.obj := B.property
    exact inferInstanceAs (Quasicategory ((ihom A.obj).obj B.obj))
  terminal := inferInstance
  products _ := inferInstance
  pullback := QCat.hasConicalPullbackOfIsofibration
  tower := QCat.hasConicalLimitIsofibrationTower
  cotensor := SimplicialCotensor.quasicategory
  isofibration_of_isIso {X Y} f hf := by
    let : IsIso f := hf
    exact quasicategoryIsofibrations.of_isIso ((ObjectProperty.ι Quasicategory).map f)
  isofibration_to_terminal {X T} hT f := by
    let h := hT.isTerminalObj (ObjectProperty.ι Quasicategory) T
    let e := terminalIsTerminal.uniqueUpToIso h
    have he : f.hom = terminal.from X.obj ≫ e.hom := h.hom_ext _ _
    rw [he]
    let : Quasicategory X.obj := X.property
    exact quasicategoryIsofibrations.comp_mem _ _ (quasicategoryIsofibrations_terminal_from _)
      (quasicategoryIsofibrations.of_isIso e.hom)
  isofibration_comp {X Y Z f g} hf hg := quasicategoryIsofibrations.comp_mem f.hom g.hom hf hg
  isofibration_piMap := by
    intro J X Y _ _ f hf
    let I : QCat.{u} ⥤ SSet.{u} := ObjectProperty.ι Quasicategory
    let α : Discrete.functor X ⟶ Discrete.functor Y := Discrete.natTrans (fun j ↦ f j.as)
    apply MorphismProperty.IsStableUnderLimitsOfShape.condition
      (W := quasicategoryIsofibrations) _ _
      _ _ (isLimitOfPreserves I (limit.isLimit (Discrete.functor X)))
      (isLimitOfPreserves I (limit.isLimit (Discrete.functor Y))) (whiskerRight α I)
      (fun j ↦ hf j.as) (I.map (Limits.Pi.map f))
    rintro ⟨j⟩
    change I.map (Limits.Pi.map f) ≫ I.map (Limits.Pi.π Y j) =
      I.map (Limits.Pi.π X j) ≫ I.map (f j)
    rw [← I.map_comp, ← I.map_comp, Limits.Pi.map_π]
  isofibration_of_isPullback {_ _ _ _ a b f g} h hf := by
    let I : QCat.{u} ⥤ SSet.{u} := ObjectProperty.ι Quasicategory
    let : CreatesLimit (cospan f g) I := QCat.createsPullbackOfIsofibration f g hf
    let : HasLimit (cospan f g ⋙ I) := hasLimit_of_iso (cospanCompIso I f g).symm
    exact quasicategoryIsofibrations.of_isPullback (I.map_isPullback h) hf
  isofibration_towerProjection := by
    intro F hF h
    let I : QCat.{u} ⥤ SSet.{u} := ObjectProperty.ι Quasicategory
    let := QCat.createsLimitIsofibrationTower F h
    exact quasicategoryIsofibrations_towerProjection (isLimitOfPreserves I (limit.isLimit F)) h
  leibnizPullback := by
    intro K L i hi X Y f hf
    exact quasicategorySimplicialCotensor_hasConicalLeibnizPullback i hf
  isofibration_leibnizMap := by
    intro K L i hi X Y f hf
    exact quasicategorySimplicialCotensor_leibniz_isIsofibration i hf
  representable_isofibration A {X Y f} hf := by
    let m := (QCat.sHomFunctorIso A)
    have h := quasicategorySimplicialCotensor_map_isIsofibration A.obj hf
    rw [SimplicialCotensor.quasicategory_postcompose] at h
    exact (quasicategoryIsofibrations.arrow_mk_iso_iff
      (Arrow.isoMk (m.app X) (m.app Y) (m.hom.naturality f).symm)).2 h

/-- The model uses the usual quasicategory isofibration class. -/
theorem quasicategoryInfinityCosmos_isofibrations_iff {X Y : QCat.{u}} (f : X ⟶ Y) :
    quasicategoryInfinityCosmos.isofibrations f ↔ quasicategoryIsofibrations f.hom :=
  Iff.rfl

-- Pull the coherent interval projection back over a directed
-- three-point nerve. Test the native representable and the
-- two-simplex boundary Leibniz map through the model fields.
set_option backward.isDefEq.respectTransparency false in
example :
    let M := quasicategoryInfinityCosmos.{0}
    let A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
    let Y : QCat.{0} := ⟨nerve (Fin 3), inferInstance⟩
    let D : QCat.{0} := ⟨coherentIso, inferInstance⟩
    let p := terminal.from D
    let g := terminal.from Y
    let hp := M.isofibration_to_terminal terminalIsTerminal p
    letI : HasPullback p g := (M.pullback p g hp).toHasLimit
    let X := pullback p g
    let f := pullback.snd p g
    let hf := M.isofibration_of_isPullback (IsPullback.of_hasPullback p g) hp
    let i := (boundary.{0} 2).ι
    let K := (boundary.{0} 2).toSSet
    let L := (Δ[2] : SSet.{0})
    letI : HasPullback ((M.cotensor K X).postcompose (M.cotensor K Y) f)
        ((M.cotensor L Y).restrict (M.cotensor K Y) i) := (M.leibnizPullback i f hf).toHasLimit
    Quasicategory (sHom A X) ∧ quasicategoryIsofibrations ((eCoyoneda SSet.{0} A).map f) ∧
      quasicategoryIsofibrations
        ((M.cotensor L X).leibnizMap (M.cotensor K X) (M.cotensor L Y) (M.cotensor K Y) i f).hom := by
  intro M A Y D p g hp X f hf i K L
  let : Mono i := inferInstanceAs (Mono (boundary.{0} 2).ι)
  exact ⟨M.functorSpaceQuasicategory A X, M.representable_isofibration A hf, M.isofibration_leibnizMap i f hf⟩

end LeanFormalizations
