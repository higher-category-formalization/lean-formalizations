module

public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.RightFibrationComponentLocalization
public import LeanFormalizations.Quasicategories.SmoothMapsOpposite
public import LeanFormalizations.Quasicategories.OneSidedFactorizations
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import all LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence
import all LeanFormalizations.Quasicategories.RightFibrationComponentLocalization

/-!
# Right-fibrant replacement under arbitrary restriction of proper objects

Here properness has the HTT variance: the opposite is smooth, so pullback
preserves **left** anodyne maps. See [HTT 4.1.2.9](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L403-L435).

The objectwise comparison uses actual maps in the slice and arbitrary right-anodyne
replacements. It does not identify a natural transformation of derived functors
or assume a translation of smoothness in Cisinski 4.4.26.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SimplicialComponents RightFibrationCategory

variable {S T A : SSet.{u}}

/-- A right-anodyne map between proper objects is inverted after every base change
and Kan replacement. Neither object has to be a right fibration. -/
theorem kanIso_pullback_of_rightAnodyne_of_proper {E F : Over S} (i : E ⟶ F)
    (he : smoothMaps (opFunctor.map E.hom)) (hf : smoothMaps (opFunctor.map F.hom))
    (hi : rightAnodyneExtensions i.left) (t : T ⟶ S) :
    IsIso (toKanHomotopyCategory.map ((Over.pullback t).map i).left) := by
  let L := factorizationData leftAnodyneExtensions leftFibrations t
  let j : Over.mk t ⟶ Over.mk L.p := Over.homMk L.i L.fac
  have h (Z : Over S) (hz : smoothMaps (opFunctor.map Z.hom)) :
      IsIso (toKanHomotopyCategory.map ((Over.pullback Z.hom).map j).left) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _
        ((smoothMaps_op_iff_preserves_leftAnodyne _).1 hz j L.hi))
  exact kanIso_pullback_comparison j i (h E he) (h F hf)
    (isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _ (smoothMaps_of_leftFibrations L.hp i hi)))

namespace RightFibrationCategory

private theorem proper_of_right (R : RightFibrationCategory S) :
    smoothMaps (opFunctor.map R.obj.hom) :=
  smoothMaps_of_leftFibrations ((rightFibrations_iff_op_leftFibrations _).1 R.property)

variable {E : Over S} (t : T ⟶ S) {R : RightFibrationCategory S}
    {R' : RightFibrationCategory T}

/-- The comparison extends the actual restricted replacement unit along the new unit.
This lifting step needs no properness. -/
theorem exists_rightReplacementComparison (i : E ⟶ R.obj)
    (j : (Over.pullback t).obj E ⟶ R'.obj) (hj : rightAnodyneExtensions j.left) :
    ∃ c : R' ⟶ (pullbackOrdinary t).obj R, j ≫ c.hom = (Over.pullback t).map i := by
  let P := (pullbackOrdinary t).obj R
  let a := (Over.pullback t).map i
  have h : HasLiftingProperty j.left P.obj.hom := hj _ P.property
  have sq : CommSq a.left j.left P.obj.hom R'.obj.hom := ⟨a.w.trans j.w.symm⟩
  have : sq.HasLift := h.sq_hasLift sq
  exact ⟨⟨Over.homMk sq.lift sq.fac_right⟩, Over.OverMorphism.ext sq.fac_left⟩

/-- Every extension is a pointwise equivalence. The proof only needs the restricted
unit to be inverted after pulling further back to each vertex and passing to Kan classes. -/
theorem properRightReplacementComparison (he : smoothMaps (opFunctor.map E.hom))
    (i : E ⟶ R.obj) (hi : rightAnodyneExtensions i.left)
    (j : (Over.pullback t).obj E ⟶ R'.obj) (hj : rightAnodyneExtensions j.left)
    (c : R' ⟶ (pullbackOrdinary t).obj R) (hc : j ≫ c.hom = (Over.pullback t).map i) :
    pointwiseEquivalences T c ∧ IsIso ((projection _).map c) := by
  refine (fun hw ↦ ⟨hw, (pointwiseEquivalences_iff_isIso_projection_map c).1 hw⟩) ?_
  intro v
  apply (isIso_vertexPullback_map_iff c v).1
  have he' : smoothMaps (opFunctor.map ((Over.pullback t).obj E).hom) :=
    smoothMaps_of_isPullback ((IsPullback.of_hasPullback E.hom t).map opEquivalence.functor) he
  let K := Over.forget (Δ[0] : SSet.{u}) ⋙ toKanHomotopyCategory
  let V := Over.pullback v ⋙ K
  have : IsIso (V.map j) :=
    kanIso_pullback_of_rightAnodyne_of_proper j he' (proper_of_right R') hj v
  change IsIso (V.map c.hom)
  rw [← isIso_comp_left_iff (V.map j), ← V.map_comp, hc]
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight (Over.pullbackComp v t) K) i).1
    (kanIso_pullback_of_rightAnodyne_of_proper i he (proper_of_right R) hi (v ≫ t))

/-- For a proper map and a right fibration on its source, take right-fibrant
replacements of its postcomposition and of the restriction of that postcomposition.
Their comparison is invertible in the ordinary RFib localization. -/
theorem exists_properPostcompositionComparison (p : A ⟶ S) (hp : smoothMaps (opFunctor.map p))
    (F : RightFibrationCategory A) :
    let D := (Over.map p).obj F.obj
    ∃ (Y : RightFibrationCategory S) (Z : RightFibrationCategory T)
      (a : D ⟶ Y.obj) (b : (Over.pullback t).obj D ⟶ Z.obj)
      (c : Z ⟶ (pullbackOrdinary t).obj Y),
      rightAnodyneExtensions a.left ∧ rightAnodyneExtensions b.left ∧
      b ≫ c.hom = (Over.pullback t).map a ∧ pointwiseEquivalences T c ∧
      IsIso ((projection _).map c) := by
  let D := (Over.map p).obj F.obj
  have hd : smoothMaps (opFunctor.map D.hom) := by
    change smoothMaps (opFunctor.map (F.obj.hom ≫ p))
    rw [opFunctor.map_comp]
    exact smoothMaps_comp _ _ (proper_of_right F) hp
  let E' := (Over.pullback t).obj D
  let L := factorizationData rightAnodyneExtensions rightFibrations D.hom
  let M := factorizationData rightAnodyneExtensions rightFibrations E'.hom
  let Y : RightFibrationCategory S := ⟨Over.mk L.p, L.hp⟩
  let Z : RightFibrationCategory T := ⟨Over.mk M.p, M.hp⟩
  let a : D ⟶ Y.obj := Over.homMk L.i L.fac
  let b : E' ⟶ Z.obj := Over.homMk M.i M.fac
  obtain ⟨c, hc⟩ := exists_rightReplacementComparison t (R := Y) (R' := Z) a b M.hi
  exact ⟨Y, Z, a, b, c, L.hi, M.hi, hc,
    properRightReplacementComparison t hd a L.hi b M.hi c hc⟩

end RightFibrationCategory

end LeanFormalizations.Quasicategories
