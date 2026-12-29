module

import LeanFormalizations.CategoryTheory.AbsoluteSplitPullback
import Mathlib.CategoryTheory.Types.Basic

/-!
# Moving absolute split-square controls

Use the actual chosen pullback lift of the mapped square; the tag is
unchanged and the Boolean label moves in both directions.
-/

open CategoryTheory CategoryTheory.Limits
open LeanFormalizations.AbsoluteSplitPullback

namespace LeanFormalizations.Regression.AbsoluteSplitPullback

section Moving

private abbrev i : Bool ⟶ (Bool × Bool) := TypeCat.ofHom (fun x => (x, false))
private abbrev j : Bool ⟶ (Bool × Fin 2) := TypeCat.ofHom (fun x => (x, 0))
private abbrev l : (Bool × Bool) ⟶ (Bool × Bool × Fin 2) :=
  TypeCat.ofHom (fun x => (x.1, x.2, 0))
private abbrev k : (Bool × Fin 2) ⟶ (Bool × Bool × Fin 2) :=
  TypeCat.ofHom (fun x => (x.1, false, x.2))
private abbrev r : (Bool × Fin 2) ⟶ Bool := TypeCat.ofHom Prod.fst
private abbrev q : (Bool × Bool × Fin 2) ⟶ (Bool × Fin 2) :=
  TypeCat.ofHom (fun x => (x.1, x.2.2))
private abbrev p : (Bool × Bool × Fin 2) ⟶ (Bool × Bool) :=
  TypeCat.ofHom (fun x => (x.1, x.2.1))

private def tagged : Type ⥤ Type where
  obj T := T × Bool
  map f := TypeCat.ofHom (fun x => (f x.1, x.2))
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem mappedPB :
    IsPullback (tagged.map i) (tagged.map j) (tagged.map l) (tagged.map k) :=
  split_square_absolute (i := i) (j := j) (l := l) (k := k) tagged
    ⟨rfl⟩ r q p rfl rfl rfl rfl

private abbrev moved : (Bool × Bool) ⟶ (Bool × Bool) :=
  TypeCat.ofHom (fun x => (Bool.not x.1, x.2))
private abbrev probeB : (Bool × Bool) ⟶ ((Bool × Bool) × Bool) :=
  moved ≫ tagged.map i
private abbrev probeX : (Bool × Bool) ⟶ ((Bool × Fin 2) × Bool) :=
  moved ≫ tagged.map j
private theorem probeComm : probeB ≫ tagged.map l = probeX ≫ tagged.map k := rfl

private theorem actual_lift_eq :
    mappedPB.lift probeB probeX probeComm = moved := by
  apply mappedPB.hom_ext
  · exact mappedPB.lift_fst probeB probeX probeComm
  · exact mappedPB.lift_snd probeB probeX probeComm

example : (mappedPB.lift probeB probeX probeComm) (false, true) = (true, true) := by
  calc
    _ = moved (false, true) :=
      congrArg (fun f : (Bool × Bool) ⟶ (Bool × Bool) => f (false, true)) actual_lift_eq
    _ = _ := rfl

example : (mappedPB.lift probeB probeX probeComm) (true, false) = (false, false) := by
  calc
    _ = moved (true, false) :=
      congrArg (fun f : (Bool × Bool) ⟶ (Bool × Bool) => f (true, false)) actual_lift_eq
    _ = _ := rfl

example : mappedPB.lift probeB probeX probeComm ≠ 𝟙 (Bool × Bool : Type) := by
  intro h
  have h' := congrArg (fun f : (Bool × Bool) ⟶ (Bool × Bool) => (f (false, true)).1)
    (actual_lift_eq.symm.trans h)
  change true = false at h'
  cases h'

end Moving

end LeanFormalizations.Regression.AbsoluteSplitPullback
