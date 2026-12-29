module

public import RiehlVerity.InfinityCosmos.SlicedProducts
public import LeanFormalizations.InfinityCosmos.SimplicialCotensorAction
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Relative cotensors

[Riehl–Verity, Elements, Proposition 1.2.22(vi)](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=38).
Compare the pullback obtained by applying the internal hom to the fiber square
with the pullback obtained by pasting the fiber square with the power square.
The comparison is the transpose of the relative evaluation itself. We also
identify restriction and postcomposition along the map into the ambient power.

The empty-weight argument specializes the proof in
[the power functor calculation](https://github.com/higher-category-formalization/lean-formalizations/blob/7c3beb4c86ca6acb13cd455adaffdd4ede51349c/RiehlVerity/InfinityCosmos/ExternalFullyFaithfulReflection.lean#L54-L76)
to a slice projection. Uses Mathlib's [preservation of terminal objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Preserves/Shapes/Terminal.lean)
by Bhavik Mehta (copyright (c) 2020 Bhavik Mehta). All rights reserved.
Mathlib is licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched Limits SimplicialCategory MonoidalCategory MonoidalClosed Opposite

open CartesianMonoidalCategory (toUnit toUnit_unique isTerminalTensorUnit)

universe v u w w'

namespace LeanFormalizations.InfinityCosmos.Slice

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {K : InfinityCosmos C} {B : C}



open SimplicialCotensor

variable (I : SSet.{v}) (p : K.Slice B)

/-- The map on ambient powers induced by the projection. -/
abbrev powerMap :=
  (K.cotensor I p.left).postcompose (K.cotensor I B) p.projection

private def emptyPower (K : InfinityCosmos C) (X : C) :
    IsTerminal (K.cotensor (⊥_ SSet.{v}) X).obj := by
  refine IsTerminal.ofUniqueHom
    (fun Y ↦ ((K.cotensor _ X).homEquiv Y).symm (initial.to _)) ?_
  intro Y f
  apply ((K.cotensor _ X).homEquiv Y).injective
  exact initialIsInitial.hom_ext _ _

theorem powerFibration : K.isofibrations (powerMap I p) := by
  let O := ⊥_ SSet.{v}
  let i : O ⟶ I := initial.to _
  have : Mono i := by unfold i; infer_instance
  let q := (K.cotensor I B).restrict (K.cotensor O B) i
  let : HasPullback (powerMap O p) q := (K.leibnizPullback i p.projection p.prop).toHasLimit
  have : IsIso (powerMap O p) :=
    isIso_of_isTerminal (emptyPower K p.left) (emptyPower K B) _
  have : IsIso (pullback.snd (powerMap O p) q) :=
    (IsPullback.of_hasPullback _ _).isIso_snd_of_isIso
  simpa only [powerMap, q, leibnizMap, pullback.lift_snd] using
    K.isofibration_comp (K.isofibration_leibnizMap i p.projection p.prop)
      (K.isofibration_of_isIso (pullback.snd (powerMap O p) q))

theorem powerLimit :
    HasConicalPullback SSet.{v} (powerMap I p) (K.cotensor I B).diagonal :=
  K.pullback _ _ (powerFibration I p)

attribute [local instance] powerLimit

/-- Underlying relative power. -/
def power : K.Slice B :=
  mk (pullback.snd (powerMap I p) (K.cotensor I B).diagonal)
    (K.isofibration_of_isPullback (IsPullback.of_hasPullback _ _) (powerFibration I p))

/-- The comparison from the relative to the ambient power. -/
def inclusion : (power I p).left ⟶ (K.cotensor I p.left).obj :=
  pullback.fst _ _

theorem powerSquare :
    IsPullback (inclusion I p) (power I p).projection (powerMap I p)
      (K.cotensor I B).diagonal :=
  IsPullback.of_hasPullback _ _


private theorem evalConst {A : C} (T : SimplicialCotensor I B) (f : A ⟶ B) :
    T.eval ≫ eHomWhiskerRight SSet.{v} (f ≫ T.diagonal) B =
      toUnit I ≫ eHomEquiv SSet.{v} f := by
  rw [eHomWhiskerRight_comp, T.eval_diagonal_assoc]
  have h : eId SSet.{v} B ≫ eHomWhiskerRight SSet.{v} f B = eHomEquiv SSet.{v} f := by
    have e := eHomEquiv_comp SSet.{v} f (𝟙 B)
    rw [Category.comp_id, eHomEquiv_id, tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc] at e
    exact e.symm
  rw [h]

theorem evaluationSquare :
    ((K.cotensor I p.left).eval ≫ eHomWhiskerRight SSet.{v} (inclusion I p) p.left) ≫
      (eCoyoneda SSet.{v} (power I p).left).map p.projection =
        toUnit I ≫ eHomEquiv SSet.{v} (power I p).projection := by
  change (_ ≫ _) ≫ eHomWhiskerLeft SSet.{v} _ p.projection = _
  erw [Category.assoc, ← eHom_whisker_exchange, ← eval_postcompose_assoc _ (K.cotensor I B),
    ← eHomWhiskerRight_comp, (powerSquare I p).w]
  exact evalConst _ _ _

/-- The evaluation as an actual simplex family of strict triangles. -/
def evaluation : I ⟶ sHom (power I p) p :=
  (isPullback (power I p) p).lift _ _ (evaluationSquare I p)

theorem evaluation_forget :
    evaluation I p ≫ (forget K B).map (power I p) p =
      (K.cotensor I p.left).eval ≫ eHomWhiskerRight SSet.{v} (inclusion I p) p.left :=
  (isPullback (power I p) p).lift_fst _ _ _


section Comparison

variable {A X : C}

private theorem comparePost (T : SimplicialCotensor I A) (U : SimplicialCotensor I B)
    (f : A ⟶ B) :
    (eCoyoneda SSet.{v} X).map (T.postcompose U f) ≫ (U.homIso X).hom =
      (T.homIso X).hom ≫ (ihom I).map ((eCoyoneda SSet.{v} X).map f) := by
  apply uncurry_injective
  erw [uncurry_homIso U (X := X), uncurry_natural_right]
  change _ = uncurry (cotensorComparison T.eval X) ≫ _
  rw [cotensorComparison, uncurry_curry]
  ext n z
  let point := fun {Y Z : C} (g : Y ⟶ Z) ↦ (eHomEquiv SSet.{v} g).app n PUnit.unit
  change (sHomComp X U.obj B).app n
    ((sHomComp X T.obj U.obj).app n (z.2, point (T.postcompose U f)), U.eval.app n z.1) =
      (sHomComp X A B).app n ((sHomComp X T.obj A).app n (z.2, T.eval.app n z.1), point f)
  erw [assoc_app, assoc_app]
  exact congrArg (fun y ↦ (sHomComp X T.obj B).app n (z.2, y))
    (congrArg (fun a ↦ a.app n z.1) (T.eval_postcompose U f))

private theorem compareConst (U : SimplicialCotensor I B) (f : X ⟶ B)
    (u : 𝟙_ SSet.{v} ⟶ (ihom I).obj (𝟙_ SSet.{v})) :
    (eHomEquiv SSet.{v} f ≫ (eCoyoneda SSet.{v} X).map U.diagonal) ≫ (U.homIso X).hom =
      u ≫ (ihom I).map (eHomEquiv SSet.{v} f) := by
  apply uncurry_injective
  erw [uncurry_homIso U (X := X), uncurry_natural_right, toUnit_unique (uncurry u) (toUnit _)]
  ext n z
  have h : eHomEquiv SSet.{v} f ≫ (eCoyoneda SSet.{v} X).map U.diagonal =
      eHomEquiv SSet.{v} (f ≫ U.diagonal) := by
    change _ ≫ eHomWhiskerLeft SSet.{v} _ _ = _
    rw [eHomWhiskerLeft, eHomEquiv_comp, rightUnitor_inv_naturality_assoc,
      tensorHom_def, Category.assoc, unitors_inv_equal]
  erw [h]
  exact congrArg (fun a ↦ a.app n z.1) (evalConst I U f)


end Comparison

variable (x : K.Slice B)

private theorem compareEvaluation :
    cotensorComparison (evaluation I p) x ≫ (ihom I).map ((forget K B).map x p) =
      ((forget K B).map x (power I p) ≫ (eCoyoneda SSet.{v} x.left).map (inclusion I p)) ≫
        ((K.cotensor I p.left).homIso x.left).hom := by
  let T := K.cotensor I p.left
  let y := power I p
  let U := forget K B
  apply uncurry_injective
  erw [uncurry_natural_right, cotensorComparison, uncurry_curry,
    uncurry_homIso T (X := x.left)]
  ext n z
  let a := (U.map x y).app n z.2
  let b := (eHomEquiv SSet.{v} (inclusion I p)).app n PUnit.unit
  let d := T.eval.app n z.1
  have h : (U.map y p).app n ((evaluation I p).app n z.1) =
      (sHomComp y.left T.obj p.left).app n (b, d) :=
    congrArg (fun k ↦ k.app n z.1) (evaluation_forget I p)
  exact (congrArg (fun k ↦ k.app n (z.2, (evaluation I p).app n z.1))
    (U.map_comp x y p)).trans ((congrArg (fun w ↦
      (sHomComp x.left y.left p.left).app n (a, w)) h).trans (assoc_app a b d).symm)

theorem compareIso : IsIso (cotensorComparison (evaluation I p) x) := by
  let U := eCoyoneda SSet.{v} x.left
  let T := K.cotensor I p.left
  let D := K.cotensor I B
  let H := ihom I
  let h : IsTerminal (H.obj (𝟙_ SSet.{v})) :=
    IsTerminal.isTerminalObj H _ isTerminalTensorUnit
  let e := isTerminalTensorUnit.uniqueUpToIso h
  let a := (isPullback x (power I p)).paste_horiz ((powerSquare I p).map U)
  let b := (isPullback x p).map H
  have c := a.of_iso (fst' := (forget K B).map x (power I p) ≫
      U.map (inclusion I p) ≫ (T.homIso x.left).hom)
    (snd' := h.from _) (f' := H.map (U.map p.projection))
    (g' := H.map (eHomEquiv SSet.{v} x.projection))
    (Iso.refl _) (T.homIso x.left) e (D.homIso x.left)
    (by erw [Iso.refl_hom, Category.id_comp, Category.assoc]) (h.hom_ext _ _)
    (comparePost I T D p.projection) (compareConst I D x.projection _)
  have eq : cotensorComparison (evaluation I p) x = (c.isoIsPullback _ _ b).hom := by
    apply b.hom_ext _ (h.hom_ext _ _)
    erw [c.isoIsPullback_hom_fst _ _ b]
    exact (compareEvaluation I p x).trans (Category.assoc _ _ _)
  rw [eq]
  infer_instance

/-- The actual simplicial cotensor in the slice, with its relative evaluation. -/
def cotensor : SimplicialCotensor I p where
  obj := power I p
  eval := evaluation I p
  isIso_comparison := compareIso I p


private theorem naturalRight {D : Type w} [Category.{v} D] [SimplicialCategory D]
    (U : EnrichedFunctor SSet.{v} D C) {y z : D} (f : y ⟶ z)
    (g : U.obj y ⟶ U.obj z) (h : eHomEquiv SSet f ≫ U.map y z = eHomEquiv SSet g)
    (a : D) :
    eHomWhiskerRight SSet f a ≫ U.map y a =
      U.map z a ≫ eHomWhiskerRight SSet g (U.obj a) := by
  unfold eHomWhiskerRight
  rw [Category.assoc, Category.assoc, U.map_comp, ← h, leftUnitor_inv_naturality_assoc,
    comp_whiskerRight_assoc, tensorHom_def', Category.assoc, ← whisker_exchange_assoc]

theorem homEquiv_forget {x : K.Slice B} (f : x ⟶ (cotensor I p).obj) :
    (cotensor I p).homEquiv x f ≫ (forget K B).map x p =
      (K.cotensor I p.left).homEquiv x.left (f.left ≫ inclusion I p) := by
  rw [homEquiv_apply, homEquiv_apply]
  erw [eHomWhiskerRight_comp SSet f.left (inclusion I p) p.left]
  exact (Category.assoc _ _ _).trans ((congrArg ((cotensor I p).eval ≫ ·)
    (naturalRight (forget K B) f f.left (point_forget f) p)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eHomWhiskerRight SSet f.left p.left)
        (evaluation_forget I p)).trans (Category.assoc _ _ _))))

private theorem homRestrict {I J : SSet.{v}} {Y Z : C}
    (T : SimplicialCotensor J Y) (U : SimplicialCotensor I Y) (i : I ⟶ J) (a : Z ⟶ T.obj) :
    U.homEquiv Z (a ≫ T.restrict U i) = i ≫ T.homEquiv Z a := by
  rw [homEquiv_apply, eHomWhiskerRight_comp, eval_restrict_assoc, homEquiv_apply]

private theorem homPost {Y Z : C} (T : SimplicialCotensor I Y) (U : SimplicialCotensor I B)
    (f : Y ⟶ B) (a : Z ⟶ T.obj) :
    U.homEquiv Z (a ≫ T.postcompose U f) = T.homEquiv Z a ≫ eHomWhiskerLeft SSet Z f := by
  rw [homEquiv_apply, eHomWhiskerRight_comp, eval_postcompose_assoc, eHom_whisker_exchange,
    homEquiv_apply, Category.assoc]

@[reassoc]
theorem restrict_inclusion {I J : SSet.{v}} (i : I ⟶ J) :
    ((cotensor J p).restrict (cotensor I p) i).left ≫ inclusion I p =
      inclusion J p ≫ (K.cotensor J p.left).restrict (K.cotensor I p.left) i := by
  apply ((K.cotensor I p.left).homEquiv _).injective
  refine (homEquiv_forget I p _).symm.trans (Eq.trans ?_
    (homRestrict _ _ i (inclusion J p)).symm)
  rw [homEquiv_apply, eval_restrict, Category.assoc]
  exact congrArg (i ≫ ·) ((evaluation_forget J p).trans (homEquiv_apply _ _).symm)

@[reassoc]
theorem postcompose_inclusion {p q : K.Slice B} (f : p ⟶ q) :
    ((cotensor I p).postcompose (cotensor I q) f).left ≫ inclusion I q =
      inclusion I p ≫ (K.cotensor I p.left).postcompose (K.cotensor I q.left) f.left := by
  apply ((K.cotensor I q.left).homEquiv _).injective
  refine (homEquiv_forget I q _).symm.trans (Eq.trans ?_
    (homPost I _ _ f.left (inclusion I p)).symm)
  rw [homEquiv_apply, eval_postcompose, homEquiv_apply]
  exact (Category.assoc _ _ _).trans ((congrArg ((cotensor I p).eval ≫ ·)
    (map_forget (cotensor I p).obj f)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ eHomWhiskerLeft SSet.{v} (power I p).left f.left)
        (evaluation_forget I p))))


theorem postSquare {p q : K.Slice B} (f : p ⟶ q) :
    IsPullback (inclusion I p) ((cotensor I p).postcompose (cotensor I q) f).left
      ((K.cotensor I p.left).postcompose (K.cotensor I q.left) f.left) (inclusion I q) := by
  refine IsPullback.of_bot ?_ (postcompose_inclusion I f).symm (powerSquare I q)
  have h := (K.cotensor I p.left).postcompose_comp (K.cotensor I q.left) (K.cotensor I B)
    f.left q.projection
  erw [triangle f] at h
  erw [triangle ((cotensor I p).postcompose (cotensor I q) f), ← h]
  exact powerSquare I p

theorem postFibration {p q : K.Slice B} {f : p ⟶ q} (hf : fibrations K B f) :
    fibrations K B ((cotensor I p).postcompose (cotensor I q) f) :=
  K.isofibration_of_isPullback (postSquare I f)
    (powerFibration I (mk f.left hf))

end

end LeanFormalizations.InfinityCosmos.Slice
