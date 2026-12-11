module

public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

import LeanFormalizations.Quasicategories.PullbackRelativeDeformation
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Homotopy equivalences of Kan pullback cospans

A homotopy equivalence between Kan fibrations over the same Kan base induces
a homotopy equivalence after pullback along a Kan test object. A comparison of
Kan cospans over different bases induces an equivalence on their actual
pullbacks when all three comparison maps are homotopy equivalences and the
same leg of both cospans is a Kan fibration. The latter is used in the
successor step of HTT Lemma 2.4.5.1.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet KanHomotopyCategory

noncomputable section

/-- The first projection of the pullback of a Kan fibration is a Kan fibration. -/
theorem kanFibration_pullback_fst {A B S : SSet.{u}} (f : A ⟶ S) (p : B ⟶ S)
    [Fibration p] : Fibration (pullback.fst f p) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2 (SSet.modelCategoryQuillen.J.rlp.of_isPullback
    (IsPullback.of_hasPullback f p).flip ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance))

/-- The second projection of the pullback of a Kan fibration is a Kan fibration. -/
theorem kanFibration_pullback_snd {A B S : SSet.{u}} (p : A ⟶ S) [Fibration p]
    (f : B ⟶ S) : Fibration (pullback.snd p f) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2 (SSet.modelCategoryQuillen.J.rlp.of_isPullback
    (IsPullback.of_hasPullback p f) ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance))

/-- The actual change of the first leg of a pullback over a common base. -/
@[expose]
def kanPullbackMapOver {A B S T : SSet.{u}} {p : A ⟶ S} {q : B ⟶ S}
    (f : A ⟶ B) (h : f ≫ q = p) (t : T ⟶ S) :
    pullback p t ⟶ pullback q t :=
  pullback.lift (pullback.fst p t ≫ f) (pullback.snd p t)
    (by rw [Category.assoc, h, pullback.condition])

private def changeBase {A S T U : SSet.{u}} (p : A ⟶ S) {t : T ⟶ S} {u' : U ⟶ S}
    (i : T ⟶ U) (h : i ≫ u' = t) : pullback p t ⟶ pullback p u' :=
  pullback.lift (pullback.fst p t) (pullback.snd p t ≫ i)
    (by rw [Category.assoc, h, pullback.condition])

private theorem directMap_isPullback {A B S T : SSet.{u}} {p : A ⟶ S} {q : B ⟶ S}
    (f : A ⟶ B) (h : f ≫ q = p) (t : T ⟶ S) :
    IsPullback (pullback.fst p t) (kanPullbackMapOver f h t) f (pullback.fst q t) := by
  have w : pullback.fst p t ≫ f = kanPullbackMapOver f h t ≫ pullback.fst q t :=
    (pullback.lift_fst _ _ _).symm
  apply IsPullback.of_isLimit' ⟨w⟩
  refine PullbackCone.IsLimit.mk w (fun c ↦ pullback.lift c.fst (c.snd ≫ pullback.snd q t) ?_)
    (fun _ ↦ pullback.lift_fst _ _ _) ?_ ?_
  · rw [← h, ← Category.assoc, c.condition, Category.assoc, pullback.condition, Category.assoc]
  · intro c
    apply pullback.hom_ext
    · simp only [kanPullbackMapOver, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, c.condition]
    · simp only [kanPullbackMapOver, Category.assoc, pullback.lift_snd]
  · intro c m hm hn
    apply pullback.hom_ext
    · rw [hm, pullback.lift_fst]
    · rw [pullback.lift_snd, ← hn, Category.assoc]
      rw [show kanPullbackMapOver f h t ≫ pullback.snd q t = pullback.snd p t from pullback.lift_snd _ _ _]

private theorem changeBase_isPullback {A S T U : SSet.{u}} (p : A ⟶ S)
    {t : T ⟶ S} {u' : U ⟶ S} (i : T ⟶ U) (h : i ≫ u' = t) :
    IsPullback (pullback.snd p t) (changeBase p i h) i (pullback.snd p u') := by
  have w : pullback.snd p t ≫ i = changeBase p i h ≫ pullback.snd p u' :=
    (pullback.lift_snd _ _ _).symm
  apply IsPullback.of_isLimit' ⟨w⟩
  refine PullbackCone.IsLimit.mk w (fun c ↦ pullback.lift (c.snd ≫ pullback.fst p u') c.fst ?_)
    (fun _ ↦ pullback.lift_snd _ _ _) ?_ ?_
  · rw [Category.assoc, pullback.condition, ← Category.assoc, ← c.condition, Category.assoc, h]
  · intro c
    apply pullback.hom_ext
    · simp only [changeBase, Category.assoc, pullback.lift_fst]
    · simp only [changeBase, Category.assoc, pullback.lift_snd_assoc, pullback.lift_snd, c.condition]
  · intro c m hm hn
    apply pullback.hom_ext
    · rw [pullback.lift_fst, ← hn, Category.assoc]
      rw [show changeBase p i h ≫ pullback.fst p u' = pullback.fst p t from pullback.lift_fst _ _ _]
    · rw [hm, pullback.lift_snd]

/-- A simplicial isomorphism of Kan complexes gives an isomorphism in the Kan homotopy category. -/
theorem isIso_kanHomotopyClass_of_isIso {X Y : KanHomotopyCategory.{u}}
    (i : X.obj ⟶ Y.obj) [IsIso i] : IsIso (classOf (X := X) (Y := Y) i) := by
  refine ⟨⟨classOf (inv i), ?_, ?_⟩⟩
  · rw [← classOf_comp, IsIso.hom_inv_id, classOf_id]
  · rw [← classOf_comp, IsIso.inv_hom_id, classOf_id]

private theorem changeBase_equivalence_of_anodyne {A S T U : SSet.{u}}
    [T.KanComplex] [U.KanComplex] (p : A ⟶ S) [Fibration p]
    {t : T ⟶ S} {u' : U ⟶ S} (i : T ⟶ U) (h : i ≫ u' = t)
    (hi : anodyneExtensions i) :
    HasSimplicialHomotopyInverse (changeBase p i h) := by
  let : Mono i := by
    change (monomorphisms SSet.{u}) i
    rw [← boundary_rlp_llp_eq_monomorphisms, ← SSet.rlp_monomorphisms]
    exact antitone_llp (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms) _ hi
  let v := pullback.snd p u'
  let : Fibration v := kanFibration_pullback_snd p u'
  obtain ⟨r, hr, H, h₀, h₁, hside⟩ := exists_relativeDeformationRetraction_of_anodyne i hi
  obtain ⟨s, K, hs, _, hk₀, hk₁, _, _⟩ :=
    exists_pullback_relativeDeformationRetraction i v r hr H h₀ h₁ hside
  let : Fibration (pullback.snd p t) := kanFibration_pullback_snd p t
  let : (pullback p t).KanComplex := isFibrant_of_fibration (pullback.snd p t)
  let : (pullback p u').KanComplex := isFibrant_of_fibration v
  let : Fibration (pullback.fst i v) := kanFibration_pullback_fst i v
  let : (pullback i v).KanComplex := isFibrant_of_fibration (pullback.fst i v)
  let A₀ : KanHomotopyCategory.{u} := ⟨pullback p t, inferInstance⟩
  let B₀ : KanHomotopyCategory.{u} := ⟨pullback p u', inferInstance⟩
  let C₀ : KanHomotopyCategory.{u} := ⟨pullback i v, inferInstance⟩
  have hv : HasSimplicialHomotopyInverse (pullback.snd i v) := by
    refine ⟨s, ⟨?_⟩, ⟨?_⟩⟩
    · rw [hs]
      exact SSet.RelativeMorphism.Homotopy.refl _
    · refine ⟨K, hk₀, hk₁, ?_⟩
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨u, _⟩
      exact u.property.elim
  let e := (changeBase_isPullback p i h).isoPullback
  let : IsIso (classOf (X := A₀) (Y := C₀) e.hom) := isIso_kanHomotopyClass_of_isIso (X := A₀) (Y := C₀) e.hom
  let : IsIso (classOf (X := C₀) (Y := B₀) (pullback.snd i v)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hv
  apply (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A₀) (Y := B₀) _).1
  have hc := congrArg (classOf (X := A₀) (Y := B₀))
    (changeBase_isPullback p i h).isoPullback_hom_snd.symm
  rw [hc, classOf_comp (X := A₀) (Y := C₀) (Z := B₀)]
  infer_instance

private theorem directMap_equivalence_of_fibration_test
    {A B S T : SSet.{u}} [A.KanComplex] [B.KanComplex] [T.KanComplex]
    {p : A ⟶ S} [Fibration p] {q : B ⟶ S} [Fibration q]
    (f : A ⟶ B) (h : f ≫ q = p) (t : T ⟶ S) [Fibration t]
    (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse (kanPullbackMapOver f h t) := by
  let : Fibration (pullback.fst q t) := kanFibration_pullback_fst q t
  let : Fibration (pullback.snd p t) := kanFibration_pullback_snd p t
  let : Fibration (pullback.snd q t) := kanFibration_pullback_snd q t
  let : (pullback p t).KanComplex := isFibrant_of_fibration (pullback.snd p t)
  let : (pullback q t).KanComplex := isFibrant_of_fibration (pullback.snd q t)
  let B₀ : KanHomotopyCategory.{u} := ⟨pullback q t, inferInstance⟩
  let A₀ : KanHomotopyCategory.{u} := ⟨pullback p t, inferInstance⟩
  have h' := hasSimplicialHomotopyInverse_pullback_snd_of_fibration f (pullback.fst q t) hf
  let : Fibration (pullback.fst f (pullback.fst q t)) := kanFibration_pullback_fst f _
  let : (pullback f (pullback.fst q t)).KanComplex :=
    isFibrant_of_fibration (pullback.fst f (pullback.fst q t))
  let C₀ : KanHomotopyCategory.{u} := ⟨pullback f (pullback.fst q t), inferInstance⟩
  let e := (directMap_isPullback f h t).isoPullback
  let : IsIso (classOf (X := A₀) (Y := C₀) e.hom) := isIso_kanHomotopyClass_of_isIso (X := A₀) (Y := C₀) e.hom
  let : IsIso (classOf (X := C₀) (Y := B₀) (pullback.snd f (pullback.fst q t))) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 h'
  apply (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A₀) (Y := B₀) _).1
  have hc := congrArg (classOf (X := A₀) (Y := B₀))
    (directMap_isPullback f h t).isoPullback_hom_snd.symm
  rw [hc, classOf_comp (X := A₀) (Y := C₀) (Z := B₀)]
  infer_instance

private theorem directMap_equivalence
    {A B S T : SSet.{u}} [A.KanComplex] [B.KanComplex] [S.KanComplex] [T.KanComplex]
    {p : A ⟶ S} [Fibration p] {q : B ⟶ S} [Fibration q]
    (f : A ⟶ B) (h : f ≫ q = p) (t : T ⟶ S)
    (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse (kanPullbackMapOver f h t) := by
  let J := SSet.modelCategoryQuillen.J.{u}
  let d := factorizationData J.rlp.llp J.rlp t
  let : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  let : d.Z.KanComplex := isFibrant_of_fibration d.p
  let a := changeBase p d.i d.fac
  let b := changeBase q d.i d.fac
  let f' := kanPullbackMapOver f h d.p
  let : Fibration (pullback.snd p t) := kanFibration_pullback_snd p t
  let : Fibration (pullback.snd q t) := kanFibration_pullback_snd q t
  let : Fibration (pullback.snd p d.p) := kanFibration_pullback_snd p d.p
  let : Fibration (pullback.snd q d.p) := kanFibration_pullback_snd q d.p
  let AP : KanHomotopyCategory.{u} := ⟨pullback p t, isFibrant_of_fibration (pullback.snd p t)⟩
  let BP : KanHomotopyCategory.{u} := ⟨pullback q t, isFibrant_of_fibration (pullback.snd q t)⟩
  let AQ : KanHomotopyCategory.{u} := ⟨pullback p d.p, isFibrant_of_fibration (pullback.snd p d.p)⟩
  let BQ : KanHomotopyCategory.{u} := ⟨pullback q d.p, isFibrant_of_fibration (pullback.snd q d.p)⟩
  let : IsIso (classOf (X := AP) (Y := AQ) a) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 <| changeBase_equivalence_of_anodyne p d.i d.fac d.hi
  let : IsIso (classOf (X := BP) (Y := BQ) b) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 <| changeBase_equivalence_of_anodyne q d.i d.fac d.hi
  let : IsIso (classOf (X := AQ) (Y := BQ) f') :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 <| directMap_equivalence_of_fibration_test f h d.p hf
  have w : kanPullbackMapOver f h t ≫ b = a ≫ f' := by
    apply pullback.hom_ext
    · simp only [b, a, f', kanPullbackMapOver, changeBase, Category.assoc,
        pullback.lift_fst_assoc, pullback.lift_fst]
    · simp only [b, a, f', kanPullbackMapOver, changeBase, Category.assoc,
        pullback.lift_snd_assoc, pullback.lift_snd]
  have : IsIso (classOf (X := AP) (Y := BP) (kanPullbackMapOver f h t) ≫ classOf (Y := BQ) b) := by
    have hw := congrArg (classOf (X := AP) (Y := BQ)) w
    rw [classOf_comp (X := AP) (Y := BP) (Z := BQ),
      classOf_comp (X := AP) (Y := AQ) (Z := BQ)] at hw
    rw [hw]
    infer_instance
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := AP) (Y := BP) _).1
    (IsIso.of_isIso_comp_right _ (classOf (Y := BQ) b))


/-- A homotopy equivalence over a common Kan base induces a homotopy equivalence
on the actual pullbacks of two Kan fibrations along a Kan test object. -/
theorem hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations
    {A B S T : SSet.{u}} [A.KanComplex] [B.KanComplex] [S.KanComplex] [T.KanComplex]
    {p : A ⟶ S} [Fibration p] {q : B ⟶ S} [Fibration q]
    (f : A ⟶ B) (h : f ≫ q = p) (t : T ⟶ S)
    (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse
      (pullback.lift (f := q) (g := t) (pullback.fst p t ≫ f) (pullback.snd p t)
        (by rw [Category.assoc, h, pullback.condition])) :=
  directMap_equivalence f h t hf

/-- A comparison of Kan cospans by simplicial homotopy equivalences induces
a simplicial homotopy equivalence on the actual pullbacks when the corresponding
first leg of each cospan is a Kan fibration. -/
theorem hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    {A B S A' B' S' : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [S.KanComplex]
    [A'.KanComplex] [B'.KanComplex] [S'.KanComplex]
    {p : B ⟶ S} [Fibration p] {t : A ⟶ S}
    {p' : B' ⟶ S'} [Fibration p'] {t' : A' ⟶ S'}
    (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S')
    (ha : a ≫ t' = t ≫ z) (hb : b ≫ p' = p ≫ z)
    (hA : HasSimplicialHomotopyInverse a)
    (hB : HasSimplicialHomotopyInverse b)
    (hS : HasSimplicialHomotopyInverse z) :
    HasSimplicialHomotopyInverse (pullback.map p t p' t' b a z hb.symm ha.symm) := by
  let N := pullback z p'
  let g : N ⟶ S := pullback.fst z p'
  let d : N ⟶ B' := pullback.snd z p'
  let j : B ⟶ N := pullback.lift p b hb.symm
  have j_g : j ≫ g = p := pullback.lift_fst _ _ _
  have j_d : j ≫ d = b := pullback.lift_snd _ _ _
  let : Fibration g := kanFibration_pullback_fst z p'
  let : N.KanComplex := isFibrant_of_fibration g
  let Bh : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  let B'h : KanHomotopyCategory.{u} := ⟨B', inferInstance⟩
  let Nh : KanHomotopyCategory.{u} := ⟨N, inferInstance⟩
  let : IsIso (classOf (X := Nh) (Y := B'h) d) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_pullback_snd_of_fibration z p' hS)
  let : IsIso (classOf (X := Bh) (Y := B'h) b) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hB
  let : IsIso (classOf (X := Bh) (Y := Nh) j ≫ classOf (Y := B'h) d) := by
    rw [← classOf_comp, j_d]
    infer_instance
  have hj : HasSimplicialHomotopyInverse j :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := Bh) (Y := Nh) _).1
      (IsIso.of_isIso_comp_right _ (classOf (X := Nh) (Y := B'h) d))
  let m := kanPullbackMapOver j j_g t
  have hm : HasSimplicialHomotopyInverse m := directMap_equivalence j j_g t hj
  let e : pullback g t ≅ pullback p' (t ≫ z) :=
    pullbackSymmetry g t ≪≫ pullbackRightPullbackFstIso z p' t ≪≫ pullbackSymmetry (t ≫ z) p'
  have he_fst : e.hom ≫ pullback.fst p' (t ≫ z) = pullback.fst g t ≫ d := by
    simp [e, d, g]
  have he_snd : e.hom ≫ pullback.snd p' (t ≫ z) = pullback.snd g t := by
    simp [e, g]
  let n := changeBase p' a ha
  let R := pullback p' t'
  let k : R ⟶ A' := pullback.snd p' t'
  let : Fibration k := kanFibration_pullback_snd p' t'
  let P := pullback p t
  let Q := pullback g t
  let M := pullback p' (t ≫ z)
  let W := pullback a k
  let : Fibration (pullback.snd p t) := kanFibration_pullback_snd p t
  let : Fibration (pullback.snd g t) := kanFibration_pullback_snd g t
  let : Fibration (pullback.snd p' (t ≫ z)) := kanFibration_pullback_snd p' (t ≫ z)
  let : Fibration (pullback.fst a k) := kanFibration_pullback_fst a k
  let Ph : KanHomotopyCategory.{u} := ⟨P, isFibrant_of_fibration (pullback.snd p t)⟩
  let Qh : KanHomotopyCategory.{u} := ⟨Q, isFibrant_of_fibration (pullback.snd g t)⟩
  let Mh : KanHomotopyCategory.{u} := ⟨M, isFibrant_of_fibration (pullback.snd p' (t ≫ z))⟩
  let Rh : KanHomotopyCategory.{u} := ⟨R, isFibrant_of_fibration k⟩
  let Wh : KanHomotopyCategory.{u} := ⟨W, isFibrant_of_fibration (pullback.fst a k)⟩
  let en : M ≅ W := (changeBase_isPullback p' a ha).isoPullback
  let : IsIso (classOf (X := Mh) (Y := Wh) en.hom) := isIso_kanHomotopyClass_of_isIso (X := Mh) (Y := Wh) en.hom
  let : IsIso (classOf (X := Wh) (Y := Rh) (pullback.snd a k)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_pullback_snd_of_fibration a k hA)
  have hn : IsIso (classOf (X := Mh) (Y := Rh) n) := by
    have eq : en.hom ≫ pullback.snd a k = n := (changeBase_isPullback p' a ha).isoPullback_hom_snd
    rw [← eq, classOf_comp (Y := Wh)]
    infer_instance
  let : IsIso (classOf (X := Mh) (Y := Rh) n) := hn
  let : IsIso (classOf (X := Qh) (Y := Mh) e.hom) := isIso_kanHomotopyClass_of_isIso (X := Qh) (Y := Mh) e.hom
  let : IsIso (classOf (X := Ph) (Y := Qh) m) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hm
  have eq : pullback.map p t p' t' b a z hb.symm ha.symm = m ≫ e.hom ≫ n := by
    apply pullback.hom_ext
    · simp only [n, changeBase, pullback.lift_fst, Category.assoc, he_fst, pullback.map]
      rw [← Category.assoc m, show m ≫ pullback.fst g t = pullback.fst p t ≫ j from
        pullback.lift_fst _ _ _, Category.assoc, j_d]
    · simp only [n, changeBase, pullback.lift_snd, Category.assoc, pullback.map]
      rw [← Category.assoc e.hom, he_snd, ← Category.assoc m,
        show m ≫ pullback.snd g t = pullback.snd p t from pullback.lift_snd _ _ _]
  apply (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := Ph) (Y := Rh) _).1
  rw [eq, classOf_comp (Y := Qh), classOf_comp (Y := Mh)]
  infer_instance

end

end LeanFormalizations.Quasicategories
