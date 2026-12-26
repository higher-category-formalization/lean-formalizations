module

public import LeanFormalizations.Quasicategories.KanPullbackCospans
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The Kan-space generator square for enriched functor restriction

[HTT A.3.2.26, generator calculation](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap0-appendix.tex#L3480-L3491).
For a mono `i : A ⟶ B`, restriction on a walking hom leads to the Leibniz cotensor
of `i` with the horizontal maps of a square of spaces. We use the literal matching
pullbacks; it is the *vertical* maps of the given square that must be fibrations.

Write `d : X ⟶ Y ×[Y'] X'` for the input gap. Interchanging the two pullbacks identifies
the output gap with the Leibniz map for `d`, on both of its projections. The projection
to the `B`-power of the original pullback is a base change of `d^A` along a fibration.
Thus it is an equivalence when `d` is, and its composite with the output gap is `d^B`.
Cancellation proves the gap test without requiring `d` to be a fibration.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.KanGeneratorSquare

open SSet
noncomputable section

variable {A B X Y X' Y' : SSet.{u}} (i : A ⟶ B)

/-- The matching object with the original domain restriction in its first coordinate. -/
abbrev matching (p : X ⟶ Y) := pullback ((ihom A).map p) ((MonoidalClosed.pre i).app Y)

/-- The canonical map to the matching object, built using the ordinary cotensor. -/
abbrev comparison (p : X ⟶ Y) : (ihom B).obj X ⟶ matching i p :=
  (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p).π

@[reassoc (attr := simp)] theorem comparison_fst (p : X ⟶ Y) :
    comparison i p ≫ pullback.fst _ _ = (MonoidalClosed.pre i).app X := pullback.lift_fst ..

@[reassoc (attr := simp)] theorem comparison_snd (p : X ⟶ Y) :
    comparison i p ≫ pullback.snd _ _ = (ihom B).map p := pullback.lift_snd ..

variable {p : X ⟶ Y} {p' : X' ⟶ Y'} {u₀ : X ⟶ X'} {v : Y ⟶ Y'} (w : CommSq p u₀ v p')

/-- Apply the two vertical arrows to matching data. -/
@[expose] def vertical : matching i p ⟶ matching i p' :=
  pullback.lift (pullback.fst _ _ ≫ (ihom A).map u₀) (pullback.snd _ _ ≫ (ihom B).map v) (by
    rw [Category.assoc, ← Functor.map_comp, ← w.w, Functor.map_comp, ← Category.assoc,
      pullback.condition, Category.assoc, Category.assoc, (MonoidalClosed.pre i).naturality])

@[reassoc (attr := simp)] theorem vertical_fst : vertical i w ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ (ihom A).map u₀ := pullback.lift_fst ..

@[reassoc (attr := simp)] theorem vertical_snd : vertical i w ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ (ihom B).map v := pullback.lift_snd ..

/-- The square obtained after applying the Leibniz cotensor to the two horizontal maps. -/
theorem square : CommSq (comparison i p) ((ihom B).map u₀) (vertical i w) (comparison i p') where
  w := by
    apply pullback.hom_ext
    · simp only [Category.assoc, vertical_fst, comparison_fst_assoc, comparison_fst, NatTrans.naturality]
    · simp only [Category.assoc, vertical_snd, comparison_snd_assoc, comparison_snd, ← Functor.map_comp, w.w]

/-- Fibrancy of a matching object does not require its horizontal map to be a fibration. -/
theorem matching_kan (p : X ⟶ Y) [Mono i] [X.KanComplex] [Y.KanComplex] :
    (matching i p).KanComplex := by
  let := kanFibration_pullback_fst ((ihom A).map p) ((MonoidalClosed.pre i).app Y)
  exact isFibrant_of_fibration (pullback.fst ((ihom A).map p) ((MonoidalClosed.pre i).app Y))

/-- Lift a horn in two steps: first in `X^A`, then against the Leibniz map for `v` to
extend the `Y` coordinate on `B` while retaining the prescribed restriction on `A`. -/
theorem vertical_fibration [Mono i] [Fibration u₀] [Fibration v] : Fibration (vertical i w) := by
  apply (modelCategoryQuillen.fibration_iff _).2
  intro W Z j hj
  constructor
  intro a b sq
  have h₁ := congrArg (· ≫ pullback.fst ((ihom A).map p') ((MonoidalClosed.pre i).app Y')) sq.w
  have h₂ := congrArg (· ≫ pullback.snd ((ihom A).map p') ((MonoidalClosed.pre i).app Y')) sq.w
  simp only [Category.assoc, vertical_fst, vertical_snd] at h₁ h₂
  let s₁ : CommSq (a ≫ pullback.fst _ _) j ((ihom A).map u₀) (b ≫ pullback.fst _ _) :=
    ⟨(Category.assoc ..).trans h₁⟩
  obtain ⟨d⟩ := ((((modelCategoryQuillen.fibration_iff _).1
    (inferInstance : Fibration ((ihom A).map u₀))) _ hj).sq_hasLift s₁).exists_lift
  have hw : (d.l ≫ (ihom A).map p) ≫ (ihom A).map v =
      (b ≫ pullback.snd _ _) ≫ (MonoidalClosed.pre i).app Y' := by
    rw [Category.assoc, ← Functor.map_comp, w.w, Functor.map_comp, ← Category.assoc,
      d.fac_right, Category.assoc, pullback.condition, Category.assoc]
  let c : Z ⟶ matching i v := pullback.lift _ _ hw
  let s₂ : CommSq (a ≫ pullback.snd _ _) j (comparison i v) c := ⟨by
    apply pullback.hom_ext
    · simp only [c, Category.assoc, comparison_fst, pullback.lift_fst]
      rw [← Category.assoc j, d.fac_left, Category.assoc, pullback.condition]
    · simpa only [c, Category.assoc, comparison_snd, pullback.lift_snd] using h₂⟩
  have hπ : Fibration (comparison i v) := fibration_pullbackObjObjπ _
  obtain ⟨e⟩ := ((((modelCategoryQuillen.fibration_iff _).1 hπ) _ hj).sq_hasLift s₂).exists_lift
  have e₁ := congrArg (· ≫ pullback.fst ((ihom A).map v) ((MonoidalClosed.pre i).app Y')) e.fac_right
  have e₂ := congrArg (· ≫ pullback.snd ((ihom A).map v) ((MonoidalClosed.pre i).app Y')) e.fac_right
  simp only [c, Category.assoc, comparison_fst, comparison_snd,
    pullback.lift_fst, pullback.lift_snd] at e₁ e₂
  refine CommSq.HasLift.mk' ⟨pullback.lift d.l e.l e₁.symm, ?_, ?_⟩
  · apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
      d.fac_left, e.fac_left]
  · apply pullback.hom_ext <;> simp only [Category.assoc, vertical_fst, vertical_snd,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc, d.fac_right, e₂]

/-- The original gap to the strict pullback in the fibrant-leg test. -/
abbrev inputGap := pullback.lift p u₀ w.w

/-- Target of the gap for the square of matching objects. -/
abbrev gapTarget := pullback (vertical i w) (comparison i p')

/-- The literal output gap. Its first coordinate is the Leibniz cotensor comparison
for `p`, and its second is postcomposition by `u₀` on `B`. -/
abbrev outputGap : (ihom B).obj X ⟶ gapTarget i w := pullback.lift _ _ (square i w).w

private theorem powerPB (K : SSet.{u}) (v : Y ⟶ Y') (p' : X' ⟶ Y') :
    IsPullback ((ihom K).map (pullback.fst v p')) ((ihom K).map (pullback.snd v p'))
      ((ihom K).map v) ((ihom K).map p') :=
  (ihom K).map_isPullback (IsPullback.of_hasPullback v p')

private theorem target_fst_eq :
    pullback.fst (vertical i w) (comparison i p') ≫ pullback.fst _ _ ≫ (ihom A).map u₀ =
      pullback.snd (vertical i w) (comparison i p') ≫ (MonoidalClosed.pre i).app X' := by
  simpa only [Category.assoc, vertical_fst, comparison_fst] using
    congrArg (· ≫ pullback.fst ((ihom A).map p') ((MonoidalClosed.pre i).app Y'))
      (pullback.condition (f := vertical i w) (g := comparison i p'))

/-- Forget the partial `X`-coordinate of the output gap target, retaining the full
`Y`- and `X'`-coordinates in the power of the original pullback. -/
def toPower : gapTarget i w ⟶ (ihom B).obj (pullback v p') :=
  (powerPB B v p').lift (pullback.fst _ _ ≫ pullback.snd _ _) (pullback.snd _ _) (by
    simpa only [Category.assoc, vertical_snd, comparison_snd] using
      congrArg (· ≫ pullback.snd ((ihom A).map p') ((MonoidalClosed.pre i).app Y'))
        (pullback.condition (f := vertical i w) (g := comparison i p')))

@[reassoc (attr := simp)] theorem toPower_fst : toPower i w ≫ (ihom B).map (pullback.fst v p') =
    pullback.fst (vertical i w) (comparison i p') ≫ pullback.snd _ _ := (powerPB B v p').lift_fst ..

@[reassoc (attr := simp)] theorem toPower_snd : toPower i w ≫ (ihom B).map (pullback.snd v p') =
    pullback.snd (vertical i w) (comparison i p') := (powerPB B v p').lift_snd ..

/-- Going through the output gap and then forgetting is the actual powered input gap. -/
@[reassoc] theorem outputGap_toPower : outputGap i w ≫ toPower i w = (ihom B).map (inputGap w) := by
  apply (powerPB B v p').hom_ext
  · simp only [outputGap, Category.assoc, toPower_fst, pullback.lift_fst_assoc, comparison_snd,
      ← Functor.map_comp, inputGap, pullback.lift_fst]
  · simp only [outputGap, Category.assoc, toPower_snd, pullback.lift_snd, ← Functor.map_comp,
      inputGap]

/-- The partial `X`-coordinate. -/
abbrev toFace : gapTarget i w ⟶ (ihom A).obj X :=
  pullback.fst (vertical i w) (comparison i p') ≫ pullback.fst _ _

private theorem face_eq : toFace i w ≫ (ihom A).map (inputGap w) =
    toPower i w ≫ (MonoidalClosed.pre i).app _ := by
  apply (powerPB A v p').hom_ext
  · rw [Category.assoc, ← Functor.map_comp, inputGap, pullback.lift_fst, Category.assoc (toPower i w),
      ← (MonoidalClosed.pre i).naturality, ← Category.assoc, toPower_fst]
    simp only [toFace, Category.assoc, pullback.condition]
  · rw [Category.assoc, ← Functor.map_comp, inputGap, pullback.lift_snd, Category.assoc (toPower i w),
      ← (MonoidalClosed.pre i).naturality, ← Category.assoc, toPower_snd]
    exact (Category.assoc ..).trans (target_fst_eq i w)

private def assemble (c : PullbackCone ((ihom A).map (inputGap w)) ((MonoidalClosed.pre i).app _)) :
    c.pt ⟶ gapTarget i w := by
  let yy := c.snd ≫ (ihom B).map (pullback.fst v p')
  let xx := c.snd ≫ (ihom B).map (pullback.snd v p')
  have hy : c.fst ≫ (ihom A).map p = yy ≫ (MonoidalClosed.pre i).app Y := by
    have h := congrArg (· ≫ (ihom A).map (pullback.fst v p')) c.condition
    simpa only [yy, Category.assoc, ← Functor.map_comp, inputGap, pullback.lift_fst,
      (MonoidalClosed.pre i).naturality] using h
  have hx : c.fst ≫ (ihom A).map u₀ = xx ≫ (MonoidalClosed.pre i).app X' := by
    have h := congrArg (· ≫ (ihom A).map (pullback.snd v p')) c.condition
    simpa only [xx, Category.assoc, ← Functor.map_comp, inputGap, pullback.lift_snd,
      (MonoidalClosed.pre i).naturality] using h
  refine pullback.lift (pullback.lift c.fst yy hy) xx ?_
  apply pullback.hom_ext
  · simpa only [Category.assoc, vertical_fst, pullback.lift_fst_assoc, comparison_fst] using hx
  · simp only [Category.assoc, vertical_snd, pullback.lift_snd_assoc, comparison_snd, xx, yy,
      ← Functor.map_comp, pullback.condition]

private theorem assemble_face (c) : assemble i w c ≫ toFace i w = c.fst := by
  simp only [assemble, toFace, pullback.lift_fst_assoc, pullback.lift_fst]

private theorem assemble_power (c) : assemble i w c ≫ toPower i w = c.snd := by
  apply (powerPB B v p').hom_ext <;>
    simp only [assemble, Category.assoc, toPower_fst, toPower_snd, pullback.lift_fst_assoc, pullback.lift_snd]

/-- Interchange the two matching conditions: the output gap target is the pullback
of the `A`-power of the original gap along restriction on its Kan target. -/
theorem isPullback_toPower : IsPullback (toFace i w) (toPower i w)
    ((ihom A).map (inputGap w)) ((MonoidalClosed.pre i).app _) := by
  apply IsPullback.of_isLimit' ⟨face_eq i w⟩
  refine PullbackCone.IsLimit.mk _ (assemble i w) (assemble_face i w) (assemble_power i w) ?_
  intro c f h₁ h₂
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · exact (Category.assoc ..).trans
        (h₁.trans ((assemble_face i w c).symm.trans (Category.assoc ..).symm))
    · have h := congrArg (· ≫ (ihom B).map (pullback.fst v p')) (h₂.trans (assemble_power i w c).symm)
      simpa only [Category.assoc, toPower_fst] using h
  · have h := congrArg (· ≫ (ihom B).map (pullback.snd v p')) (h₂.trans (assemble_power i w c).symm)
    simpa only [Category.assoc, toPower_snd] using h

/-- Interchanging the matching conditions identifies the two strict pullbacks. -/
def gapTargetIso : gapTarget i w ≅ matching i (inputGap w) := (isPullback_toPower i w).isoPullback

@[reassoc (attr := simp)] theorem gapTargetIso_fst :
    (gapTargetIso i w).hom ≫ pullback.fst _ _ = toFace i w := (isPullback_toPower i w).isoPullback_hom_fst

@[reassoc (attr := simp)] theorem gapTargetIso_snd :
    (gapTargetIso i w).hom ≫ pullback.snd _ _ = toPower i w := (isPullback_toPower i w).isoPullback_hom_snd

/-- Under the interchange isomorphism the gap itself is the Leibniz map for the input gap. -/
theorem outputGap_gapTargetIso : outputGap i w ≫ (gapTargetIso i w).hom = comparison i (inputGap w) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, gapTargetIso_fst, toFace, outputGap, pullback.lift_fst_assoc, comparison_fst]
  · simp only [Category.assoc, gapTargetIso_snd, outputGap_toPower, comparison_snd]

private def powerHomotopy (K : SSet.{u}) {f g : X ⟶ Y} (h : SSet.Homotopy f g) :
    SSet.Homotopy ((ihom K).map f) ((ihom K).map g) := by
  let e := (α_ K ((ihom K).obj X) (Δ[1] : SSet.{u})).inv ≫ (ihom.ev K).app X ▷ Δ[1]
  refine simplicialHomotopyOfCylinder (curry (e ≫ h.h)) ?_ ?_
  · apply uncurry_injective
    have w : K ◁ (ι₀ (X := (ihom K).obj X)) ≫ e = (ihom.ev K).app X ≫ ι₀ := rfl
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, w, Category.assoc, h.h₀, uncurry_ihom_map]
  · apply uncurry_injective
    have w : K ◁ (ι₁ (X := (ihom K).obj X)) ≫ e = (ihom.ev K).app X ≫ ι₁ := rfl
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, w, Category.assoc, h.h₁, uncurry_ihom_map]

/-- Cotensoring preserves a specified simplicial homotopy equivalence without a
fibrancy hypothesis on the weight. -/
theorem power_homotopyInverse (K : SSet.{u}) {f : X ⟶ Y} (h : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse ((ihom K).map f) := by
  obtain ⟨g, ⟨s⟩, ⟨t⟩⟩ := h
  refine ⟨(ihom K).map g, ⟨?_⟩, ⟨?_⟩⟩
  · have H := powerHomotopy K s
    rw [(ihom K).map_comp, (ihom K).map_id] at H
    exact H
  · have H := powerHomotopy K t
    rw [(ihom K).map_comp, (ihom K).map_id] at H
    exact H

variable [Mono i] [X.KanComplex] [X'.KanComplex]
  [Fibration u₀] [Fibration v]

/-- The right projection of the interchanged pullback is a homotopy equivalence:
it base changes the `A`-power of the gap along a Kan fibration. -/
private theorem toPower_inverse (h : HasSimplicialHomotopyInverse (inputGap w)) :
    HasSimplicialHomotopyInverse (toPower i w) := by
  let := kanFibration_pullback_snd v p'
  let : (pullback v p').KanComplex := isFibrant_of_fibration (pullback.snd v p')
  let f := (ihom A).map (inputGap w)
  let g := (MonoidalClosed.pre i).app (pullback v p')
  let hfg := isPullback_toPower i w
  let := kanFibration_pullback_fst f g
  let := vertical_fibration i w
  let := kanFibration_pullback_snd (vertical i w) (comparison i p')
  let P : KanHomotopyCategory.{u} := ⟨gapTarget i w, isFibrant_of_fibration
    (pullback.snd (vertical i w) (comparison i p'))⟩
  let Q : KanHomotopyCategory.{u} := ⟨pullback f g, isFibrant_of_fibration (pullback.fst f g)⟩
  let R : KanHomotopyCategory.{u} := ⟨(ihom B).obj (pullback v p'), inferInstance⟩
  let := isIso_kanHomotopyClass_of_isIso (X := P) (Y := Q) hfg.isoPullback.hom
  let := (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := Q) (Y := R) _).2
    (hasSimplicialHomotopyInverse_pullback_snd_of_fibration f g (power_homotopyInverse A h))
  apply (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := P) (Y := R) _).1
  rw [← hfg.isoPullback_hom_snd, KanHomotopyCategory.classOf_comp (Y := Q)]
  infer_instance

/-- The actual gap for the generated square is a simplicial homotopy equivalence. The
original gap need not be a fibration: cancel `toPower` in the Kan homotopy category. -/
theorem outputGap_inverse (h : HasSimplicialHomotopyInverse (inputGap w)) :
    HasSimplicialHomotopyInverse (outputGap i w) := by
  let := kanFibration_pullback_snd v p'
  let : (pullback v p').KanComplex := isFibrant_of_fibration (pullback.snd v p')
  let := vertical_fibration i w
  let := kanFibration_pullback_snd (vertical i w) (comparison i p')
  let P : KanHomotopyCategory.{u} := ⟨(ihom B).obj X, inferInstance⟩
  let Q : KanHomotopyCategory.{u} := ⟨gapTarget i w, isFibrant_of_fibration
    (pullback.snd (vertical i w) (comparison i p'))⟩
  let R : KanHomotopyCategory.{u} := ⟨(ihom B).obj (pullback v p'), inferInstance⟩
  let := (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := Q) (Y := R) _).2
    (toPower_inverse i w h)
  have hc : IsIso (KanHomotopyCategory.classOf (X := P) (Y := Q) (outputGap i w) ≫
      KanHomotopyCategory.classOf (X := Q) (Y := R) (toPower i w)) := by
    rw [← KanHomotopyCategory.classOf_comp, outputGap_toPower]
    exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 (power_homotopyInverse B h)
  apply (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := P) (Y := Q) _).1
  exact IsIso.of_isIso_comp_right _ (KanHomotopyCategory.classOf (X := Q) (Y := R) (toPower i w))

/-- The Kan-space assertion used after the walking-generator identification in HTT
A.3.2.26: four Kan corners, two fibrational verticals, and the fibrant-leg gap test. -/
theorem generator [Y.KanComplex] [Y'.KanComplex] (h : HasSimplicialHomotopyInverse (inputGap w)) :
    ((ihom B).obj X).KanComplex ∧ (matching i p).KanComplex ∧
    ((ihom B).obj X').KanComplex ∧ (matching i p').KanComplex ∧
    Fibration ((ihom B).map u₀) ∧ Fibration (vertical i w) ∧
    HasSimplicialHomotopyInverse (outputGap i w) :=
  ⟨inferInstance, matching_kan i p, inferInstance, matching_kan i p', inferInstance,
    vertical_fibration i w, outputGap_inverse i w h⟩

end
end LeanFormalizations.Quasicategories.KanGeneratorSquare
