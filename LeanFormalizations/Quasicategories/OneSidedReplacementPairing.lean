module

public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.OneSidedFactorizations
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# The pullback pairing of left and right replacement units

The two units in the proof of
[Hebestreit–Heuts–Ruit, Proposition 5.5](https://arxiv.org/pdf/2111.00069v2#page=26)
have a common comparison obtained by pulling the left and right replacements
back against one another. The comparison uses the actual slice pullbacks.
A final test reduction uses right-fibrant test objects over the original base.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {A B E F : SSet.{u}} (f : A ⟶ B) (p : E ⟶ A) (q : F ⟶ A)

/-- The unit into the restriction of a factorization of the composite over the new base.
It is the mate of the first factor under postcomposition and pullback. -/
noncomputable def factoredBaseChangeUnit {P Q : MorphismProperty SSet.{u}}
    (L : MapFactorizationData P Q (p ≫ f)) :
    Over.mk p ⟶ (Over.pullback f).obj (Over.mk L.p) :=
  Over.homMk (pullback.lift L.i p L.fac) (by simp)

@[reassoc (attr := simp)]
theorem factoredBaseChangeUnit_fst {P Q : MorphismProperty SSet.{u}}
    (L : MapFactorizationData P Q (p ≫ f)) :
    (factoredBaseChangeUnit f p L).left ≫ pullback.fst L.p f = L.i := by
  simp [factoredBaseChangeUnit]

@[reassoc (attr := simp)]
theorem factoredBaseChangeUnit_snd {P Q : MorphismProperty SSet.{u}}
    (L : MapFactorizationData P Q (p ≫ f)) :
    (factoredBaseChangeUnit f p L).left ≫ pullback.snd L.p f = p :=
  Over.w (factoredBaseChangeUnit f p L)

theorem factoredBaseChangeUnit_eq_mate {P Q : MorphismProperty SSet.{u}}
    (L : MapFactorizationData P Q (p ≫ f)) :
    factoredBaseChangeUnit f p L =
      ((Over.mapPullbackAdj f).homEquiv (Over.mk p) (Over.mk L.p)) (Over.homMk L.i L.fac) := by
  simp [Over.mapPullbackAdj, factoredBaseChangeUnit]

/-- The two actual replacement units give equal composites into the common pairing.
Each outgoing comparison has the indicated projections and horn-lifting property. -/
theorem exists_factoredBaseChangeUnit_pairing
    (L : MapFactorizationData leftAnodyneExtensions leftFibrations (p ≫ f))
    (R : MapFactorizationData rightAnodyneExtensions rightFibrations (q ≫ f)) :
    ∃ (left : pullback (pullback.snd L.p f) q ⟶ pullback L.p R.p)
      (right : pullback (pullback.snd R.p f) p ⟶ pullback L.p R.p),
      rightAnodyneExtensions left ∧ leftAnodyneExtensions right ∧
      left ≫ pullback.fst L.p R.p =
        pullback.fst (pullback.snd L.p f) q ≫ pullback.fst L.p f ∧
      left ≫ pullback.snd L.p R.p = pullback.snd (pullback.snd L.p f) q ≫ R.i ∧
      right ≫ pullback.fst L.p R.p = pullback.snd (pullback.snd R.p f) p ≫ L.i ∧
      right ≫ pullback.snd L.p R.p =
        pullback.fst (pullback.snd R.p f) p ≫ pullback.fst R.p f ∧
      ((Over.pullback q).map (factoredBaseChangeUnit f p L)).left ≫ left =
        (pullbackSymmetry p q).hom ≫
          ((Over.pullback p).map (factoredBaseChangeUnit f q R)).left ≫ right := by
  let i : Over.mk (p ≫ f) ⟶ Over.mk L.p := Over.homMk L.i L.fac
  let j : Over.mk (q ≫ f) ⟶ Over.mk R.p := Over.homMk R.i R.fac
  let left := (pullbackLeftPullbackSndIso L.p f q).hom ≫
    (pullbackSymmetry L.p (q ≫ f)).hom ≫ ((Over.pullback L.p).map j).left ≫
    (pullbackSymmetry R.p L.p).hom
  let right := (pullbackLeftPullbackSndIso R.p f p).hom ≫
    (pullbackSymmetry R.p (p ≫ f)).hom ≫ ((Over.pullback R.p).map i).left
  have h₁ : rightAnodyneExtensions left := by
    let W := rightFibrations.llp
    change W _
    exact W.comp_mem _ _ (W.of_isIso _) (W.comp_mem _ _ (W.of_isIso _)
      (W.comp_mem _ _ (smoothMaps_of_leftFibrations L.hp j R.hi) (W.of_isIso _)))
  have h₂ : leftAnodyneExtensions right := by
    let W := leftFibrations.llp
    change W _
    exact W.comp_mem _ _ (W.of_isIso _) (W.comp_mem _ _ (W.of_isIso _)
      (leftAnodyne_pullback_of_rightFibrations R.hp i L.hi))
  refine ⟨left, right, h₁, h₂, ?_, ?_, ?_, ?_, ?_⟩
  · simp [left, j, Over.pullback_map_left]
  · simp [left, j, Over.pullback_map_left]
  · simp [right, i, Over.pullback_map_left]
  · simp [right, i, Over.pullback_map_left]
  · apply pullback.hom_ext
    · simp [left, right, i, j, Over.pullback_map_left]
    · simp [left, right, i, j, Over.pullback_map_left]

/-- The two pulled-back units are inverted by Kan replacement together. -/
theorem kanIso_pullback_factoredBaseChangeUnit_iff
    (L : MapFactorizationData leftAnodyneExtensions leftFibrations (p ≫ f))
    (R : MapFactorizationData rightAnodyneExtensions rightFibrations (q ≫ f)) :
    IsIso (toKanHomotopyCategory.map ((Over.pullback q).map (factoredBaseChangeUnit f p L)).left) ↔
    IsIso (toKanHomotopyCategory.map ((Over.pullback p).map (factoredBaseChangeUnit f q R)).left) := by
  obtain ⟨left, right, hl, hr, _, _, _, _, h⟩ := exists_factoredBaseChangeUnit_pairing f p q L R
  let K := toKanHomotopyCategory
  let a := ((Over.pullback q).map (factoredBaseChangeUnit f p L)).left
  let b := ((Over.pullback p).map (factoredBaseChangeUnit f q R)).left
  let s := (pullbackSymmetry p q).hom
  let : IsIso (K.map left) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions (rightAnodyneExtensions_le_anodyneExtensions _ hl)
  let : IsIso (K.map right) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions (leftAnodyneExtensions_le_anodyneExtensions _ hr)
  let : IsIso (K.map s) := K.map_isIso _
  change IsIso (K.map a) ↔ IsIso (K.map b)
  calc
    IsIso (K.map a) ↔ IsIso (K.map a ≫ K.map left) :=
      (isIso_comp_right_iff (K.map a) (K.map left)).symm
    _ ↔ IsIso (K.map s ≫ K.map b ≫ K.map right) := by
      simp only [← K.map_comp]
      exact iff_of_eq (congrArg (fun k ↦ IsIso (K.map k)) h)
    _ ↔ IsIso (K.map b ≫ K.map right) := isIso_comp_left_iff _ _
    _ ↔ IsIso (K.map b) := isIso_comp_right_iff _ _

/-- Among left fibrations, it suffices to test Kan invertibility against right fibrations.
A right-anodyne replacement of an arbitrary test gives the vertical comparisons. -/
theorem kanIso_pullback_of_leftFibrations_of_rightFibrationTests {X Y : Over A}
    (i : X ⟶ Y) (hx : leftFibrations X.hom) (hy : leftFibrations Y.hom)
    (h : ∀ ⦃T : SSet.{u}⦄ (t : T ⟶ A), rightFibrations t →
      IsIso (toKanHomotopyCategory.map ((Over.pullback t).map i).left))
    {T : SSet.{u}} (t : T ⟶ A) :
    IsIso (toKanHomotopyCategory.map ((Over.pullback t).map i).left) := by
  let D := factorizationData rightAnodyneExtensions rightFibrations t
  let j : Over.mk t ⟶ Over.mk D.p := Over.homMk D.i D.fac
  let a := (pullbackSymmetry X.hom t).hom ≫ ((Over.pullback X.hom).map j).left ≫
    (pullbackSymmetry D.p X.hom).hom
  let b := (pullbackSymmetry Y.hom t).hom ≫ ((Over.pullback Y.hom).map j).left ≫
    (pullbackSymmetry D.p Y.hom).hom
  have h₁ : ((Over.pullback t).map i).left ≫ b = a ≫ ((Over.pullback D.p).map i).left := by
    apply pullback.hom_ext <;> simp [a, b, j, Over.pullback_map_left]
  let K := toKanHomotopyCategory
  let : IsIso (K.map ((Over.pullback X.hom).map j).left) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _ (smoothMaps_of_leftFibrations hx j D.hi))
  let : IsIso (K.map ((Over.pullback Y.hom).map j).left) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _ (smoothMaps_of_leftFibrations hy j D.hi))
  let : IsIso (K.map a) := by
    dsimp [a]
    simp only [Functor.map_comp]
    infer_instance
  let : IsIso (K.map b) := by
    dsimp [b]
    simp only [Functor.map_comp]
    infer_instance
  let : IsIso (K.map ((Over.pullback D.p).map i).left) := h D.p D.hp
  apply (isIso_comp_right_iff (K.map ((Over.pullback t).map i).left) (K.map b)).1
  rw [← K.map_comp, h₁, K.map_comp]
  infer_instance

end LeanFormalizations.Quasicategories
