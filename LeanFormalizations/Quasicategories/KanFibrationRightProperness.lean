module

public import LeanFormalizations.Quasicategories.KanFibrationAnodyneBaseChange
public import LeanFormalizations.Quasicategories.KanQuillenSliceModel
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.Cisinski3128

noncomputable section

/-- The actual anodyne base-change theorem in the slice, transported by the
    original projection from the pullback against an identity. -/
private theorem pullback_snd_inverted_of_anodyne
    {A X Y : SSet.{u}} (i : A ⟶ Y) (p : X ⟶ Y) [Fibration p]
    (hi : anodyneExtensions i) :
    IsIso (toKanHomotopyCategory.map (pullback.snd i p)) := by
  let L := Over.pullback p
  let m : Over.mk i ⟶ Over.mk (𝟙 Y) := Over.homMk i (Category.comp_id _)
  have hm : (L.map m).left ≫ pullback.snd (𝟙 Y) p = pullback.snd i p := Over.w _
  let : IsIso (toKanHomotopyCategory.map (L.map m).left) :=
    isIso_toKanHomotopyCategory_map_slicePullback_of_anodyne_of_kanFibration p m hi
  rw [← hm, CategoryTheory.Functor.map_comp]
  infer_instance

/-- Arbitrary Kan-fibration base change of an inverted map in the canonical
    pullback. The factorization is made in the ordinary horn lifting system;
    no right properness or fibrancy of the original objects is assumed. -/
private theorem pullback_snd_inverted
    {A X Y : SSet.{u}} (g : A ⟶ Y) (p : X ⟶ Y) [Fibration p]
    (hg : IsIso (toKanHomotopyCategory.map g)) :
    IsIso (toKanHomotopyCategory.map (pullback.snd g p)) := by
  let J := SSet.modelCategoryQuillen.J.{u}
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp g
  let K := toKanHomotopyCategory.{u}
  have hi : anodyneExtensions d.i := anodyneExtensions_eq_llp_rlp.symm ▸ d.hi
  have : IsIso (K.map d.i) := isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi
  have hcomp : IsIso (K.map d.i ≫ K.map d.p) := by
    rw [← CategoryTheory.Functor.map_comp, d.fac]
    exact hg
  have hdp : IsIso (K.map d.p) :=
    (isIso_comp_left_iff (K.map d.i) (K.map d.p)).1 hcomp
  let : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have hdR : (monomorphisms SSet.{u}).rlp d.p :=
    (rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration d.p).2 hdp
  let t := pullback.fst d.p p
  let : Fibration t := (SSet.modelCategoryQuillen.fibration_iff _).2
    (J.rlp.of_isPullback (IsPullback.of_hasPullback d.p p).flip
      ((SSet.modelCategoryQuillen.fibration_iff _).1 (inferInstance : Fibration p)))
  let : IsIso (K.map (pullback.snd d.i t)) := pullback_snd_inverted_of_anodyne d.i t hi
  let : Fibration (pullback.snd d.p p) := (SSet.modelCategoryQuillen.fibration_iff _).2
    (J.rlp.of_isPullback (IsPullback.of_hasPullback d.p p) d.hp)
  have hpbR : (monomorphisms SSet.{u}).rlp (pullback.snd d.p p) :=
    (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback d.p p) hdR
  let : IsIso (K.map (pullback.snd d.p p)) :=
    (rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration _).1 hpbR
  let e := pullbackRightPullbackFstIso d.p p d.i
  have paste : e.inv ≫ pullback.snd d.i t ≫ pullback.snd d.p p =
      pullback.snd (d.i ≫ d.p) p :=
    pullbackRightPullbackFstIso_inv_snd_snd d.p p d.i
  have htotal : IsIso (K.map (pullback.snd (d.i ≫ d.p) p)) := by
    rw [← paste, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    infer_instance
  have hq :
      (pullback.congrHom d.fac (rfl : p = p)).inv ≫ pullback.snd (d.i ≫ d.p) p =
        pullback.snd g p := by
    rw [pullback.congrHom_inv, pullback.lift_snd, Category.comp_id]
  let : IsIso (K.map (pullback.snd (d.i ≫ d.p) p)) := htotal
  rw [← hq, CategoryTheory.Functor.map_comp]
  infer_instance

/-- Cisinski Corollary 3.1.28, first assertion: a supplied Cartesian square
    over an arbitrary Kan fibration pulls an inverted base map to an
    inverted map on total objects. Inversion in the actual Kan homotopy
    category is the weak-equivalence class of the Kan--Quillen model. -/
theorem baseChange_weq_of_kanFibration
    {X' X Y' Y : SSet.{u}} {p' : X' ⟶ Y'} {f : X' ⟶ X}
    {g : Y' ⟶ Y} {p : X ⟶ Y} (sq : IsPullback p' f g p)
    [Fibration p] (hg : IsIso (toKanHomotopyCategory.map g)) :
    IsIso (toKanHomotopyCategory.map f) := by
  have : IsIso (toKanHomotopyCategory.map (pullback.snd g p)) :=
    pullback_snd_inverted g p hg
  rw [← sq.isoPullback_hom_snd, CategoryTheory.Functor.map_comp]
  infer_instance

/-- Cisinski Corollary 3.1.28, second assertion: the pullback of the same
    Kan fibration is inverted if the original Kan fibration is inverted.
    This uses the arbitrary raw-map trivial-fibration criterion. -/
theorem baseChange_trivial_kanFibration
    {X' X Y' Y : SSet.{u}} {p' : X' ⟶ Y'} {f : X' ⟶ X}
    {g : Y' ⟶ Y} {p : X ⟶ Y} (sq : IsPullback p' f g p)
    [Fibration p] (hp : IsIso (toKanHomotopyCategory.map p)) :
    IsIso (toKanHomotopyCategory.map p') := by
  let J := SSet.modelCategoryQuillen.J.{u}
  let : Fibration p' := (SSet.modelCategoryQuillen.fibration_iff _).2
    (J.rlp.of_isPullback sq.flip
      ((SSet.modelCategoryQuillen.fibration_iff _).1 (inferInstance : Fibration p)))
  have hR : (monomorphisms SSet.{u}).rlp p :=
    (rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration p).2 hp
  have hR' : (monomorphisms SSet.{u}).rlp p' :=
    (monomorphisms SSet.{u}).rlp.of_isPullback sq.flip hR
  exact (rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration p').1 hR'

/-- Cisinski Corollary 3.1.28 in the named Kan–Quillen model, for the four
maps of one supplied Cartesian square with Kan right vertical map. -/
theorem kanQuillen_rightProperness
    {X' X Y' Y : SSet.{u}} {p' : X' ⟶ Y'} {f : X' ⟶ X}
    {g : Y' ⟶ Y} {p : X ⟶ Y} (sq : IsPullback p' f g p) :
    letI : ModelCategory SSet.{u} := KanQuillen.model
    Fibration p →
      (weakEquivalences SSet.{u} g → weakEquivalences SSet.{u} f) ∧
        (weakEquivalences SSet.{u} p → weakEquivalences SSet.{u} p') := by
  let _ : ModelCategory SSet.{u} := KanQuillen.model
  intro hp
  let _ : Fibration p := hp
  exact ⟨baseChange_weq_of_kanFibration sq, baseChange_trivial_kanFibration sq⟩

end

end LeanFormalizations.Quasicategories.Cisinski3128
