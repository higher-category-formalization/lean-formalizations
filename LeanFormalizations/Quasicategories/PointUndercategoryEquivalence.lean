module

public import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
import LeanFormalizations.Quasicategories.GeneralFatPointJoinEquivalence
import LeanFormalizations.Quasicategories.UndercategoryLeftFibration
import LeanFormalizations.Quasicategories.PointFatJoinMono
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinUnderColimits
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Comparing the two models of the point undercategory

The comparison is the vertex case of HTT Proposition 4.2.1.5. The
proof uses the comparison of the actual point joins and preserves
the specified starting point in the simplicial tests.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open CartesianMonoidalCategory (lift fst)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

open SSet

noncomputable section

private theorem extends_of_mono_categoricalEquivalence {A B Q : SSet.{u}} [Q.Quasicategory]
    (i : A ⟶ B) [Mono i] (hi : categoricalEquivalences i) (a : A ⟶ Q) :
    ∃ b : B ⟶ Q, i ≫ b = a := by
  let p := (pre i).app Q
  have hp := rlp_monomorphisms_equivalenceCoreMap_of_categoricalEquivalences
    (quasicategoryIsofibrations_pre_of_mono i Q) ((categoricalEquivalences_iff_pre i).1 hi Q)
  obtain ⟨sec, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms hp
  let T := (Δ[0] : SSet.{u})
  let : T.KanComplex := kanComplex_standardPoint
  let E := equivalenceCoreLiftEquiv T ((ihom A).obj Q)
  let l := E.symm (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A Q a))
  let v := l ≫ sec ≫ (equivalenceCore ((ihom B).obj Q)).ι
  let b := (functionSpaceVertexEquiv B Q).symm (SSet.yonedaEquiv v)
  refine ⟨b, (functionSpaceVertexEquiv A Q).injective ?_⟩
  rw [← functionSpaceVertexEquiv_pre, show functionSpaceVertexEquiv B Q b = SSet.yonedaEquiv v
    from (functionSpaceVertexEquiv B Q).apply_symm_apply _]
  have h : v ≫ p = SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A Q a) := by
    simp only [v, Category.assoc, ← equivalenceCoreMap_ι]
    rw [reassoc_of% hs]
    exact E.apply_symm_apply _
  calc
    _ = SSet.yonedaEquiv (v ≫ p) := (SSet.yonedaEquiv_comp _ _).symm
    _ = _ := by rw [h, Equiv.apply_symm_apply]

private theorem extends_across_categoricalEquivalence_relative
    {L A B Q : SSet.{u}} [Q.Quasicategory] (f : A ⟶ B) (l : L ⟶ A) [Mono (l ≫ f)]
    (hf : categoricalEquivalences f) (a : A ⟶ Q) :
    ∃ b : B ⟶ Q, (l ≫ f) ≫ b = l ≫ a := by
  let d := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp f
  let : Mono d.i := d.hi
  have hi : categoricalEquivalences d.i := by
    apply categoricalEquivalences.of_postcomp _ d.p
      (categoricalEquivalence_of_rlp_monomorphisms d.hp)
    rw [d.fac]
    exact hf
  obtain ⟨c, hc⟩ := extends_of_mono_categoricalEquivalence d.i hi a
  have sq : CommSq (l ≫ d.i) (l ≫ f) d.p (𝟙 B) := by
    constructor
    rw [Category.assoc, d.fac, Category.comp_id]
  let := d.hp (l ≫ f) (monomorphisms.infer_property _)
  exact ⟨sq.lift ≫ c, by rw [← Category.assoc, sq.fac_left, Category.assoc, hc]⟩

private abbrev point : SSet.{u} := Δ[0]
private abbrev fat := pointFatJoinUnderLeft.{u}
private abbrev ordinary := simplicialJoinUnderLeft point.{u}
private abbrev comparison := pointFatJoinComparisonUnderNatTrans.{u}
private abbrev vertexObject {X : SSet.{u}} (x : X _⦋0⦌) : Under point.{u} :=
  Under.mk (SSet.const x : point.{u} ⟶ X)

private abbrev ordinaryEquiv (T : SSet.{u}) {X : SSet.{u}} (x : X _⦋0⦌) :=
  (simplicialJoinUnderLeftAdjunction point.{u}).homEquiv T (vertexObject x)

private def fatEquiv (T : SSet.{u}) {X : SSet.{u}} (x : X _⦋0⦌) :
    (fat.obj T ⟶ vertexObject x) ≃ (T ⟶ fixedSourceArrows x) :=
  have h : SSet.yonedaEquiv (vertexObject x).hom = x := SSet.yonedaEquiv_const _
  Eq.ndrec (motive := fun y ↦ (fat.obj T ⟶ vertexObject x) ≃ (T ⟶ fixedSourceArrows y))
    (pointFatJoinUnderHomEquiv T (vertexObject x)) h

private theorem fatEquiv_onCylinder (T : SSet.{u}) {X : SSet.{u}} (x : X _⦋0⦌)
    (a : fat.obj T ⟶ vertexObject x) :
    (fixedSourceArrowsHomEquiv x (fatEquiv T x a)).val = pointFatJoinCylinder T ≫ a.right := by
  let y := SSet.yonedaEquiv (vertexObject x).hom
  let E := pointFatJoinUnderHomEquiv T (vertexObject x)
  have cylinder (z : X _⦋0⦌) (e : y = z) :
      (fixedSourceArrowsHomEquiv z
        ((Eq.ndrec (motive := fun w ↦ (fat.obj T ⟶ vertexObject x) ≃ (T ⟶ fixedSourceArrows w))
          E e) a)).val = pointFatJoinCylinder T ≫ a.right := by
    cases e
    exact pointFatJoinUnderHomEquiv_onCylinder a
  exact cylinder x (SSet.yonedaEquiv_const _)

private theorem fatEquiv_naturality {T U X : SSet.{u}} (x : X _⦋0⦌) (i : T ⟶ U)
    (a : fat.obj U ⟶ vertexObject x) :
    fatEquiv T x (fat.map i ≫ a) = i ≫ fatEquiv U x a := by
  apply (fixedSourceArrowsHomEquiv x).injective
  apply Subtype.ext
  rw [fatEquiv_onCylinder, fixedSourceArrowsHomEquiv_naturality, fatEquiv_onCylinder, Under.comp_right]
  exact pointFatJoinMap_onCylinder_assoc i a.right

set_option backward.isDefEq.respectTransparency false in
private theorem compare_test {T X : SSet.{u}} (x : X _⦋0⦌)
    (a : T ⟶ joinExtensions (SSet.const x : point.{u} ⟶ X)) :
    fatEquiv T x (comparison.app T ≫ (ordinaryEquiv T x).symm a) =
      a ≫ pointUndercategoryToFixedSourceArrows x := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro e
  let j : (Δ[n] : SSet.{u}) ⟶ T := SSet.yonedaEquiv.symm e
  let b := (ordinaryEquiv T x).symm a
  let A := fatEquiv T x (comparison.app T ≫ b)
  let c := pointUndercategoryToFixedSourceArrows x
  have ha : (ordinaryEquiv (Δ[n] : SSet.{u}) x).symm (j ≫ a) = ordinary.map j ≫ b :=
    by
      let P := vertexObject x
      change (ordinaryEquiv _ x).symm (j ≫ a) = ordinary.map j ≫ (ordinaryEquiv _ x).symm a
      exact (simplicialJoinUnderLeftAdjunction point.{u}).homEquiv_naturality_left_symm
        (Y := P) j a
  have hj : j ≫ A = (j ≫ a) ≫ c := by
    apply (fixedSourceArrowsHomEquiv x).injective
    apply Subtype.ext
    rw [fixedSourceArrowsHomEquiv_naturality, pointUndercategoryToFixedSourceArrows_computation]
    change _ = cylinderToPrefixPointJoin n ≫ ((ordinaryEquiv (Δ[n] : SSet.{u}) x).symm (j ≫ a)).right
    rw [congrArg Under.Hom.right ha, Under.comp_right]
    change ((Δ[1] : SSet.{u}) ◁ j) ≫ (fixedSourceArrowsHomEquiv x A).val =
      cylinderToPrefixPointJoin n ≫ (ordinary.map j).right ≫ b.right
    have hA : (fixedSourceArrowsHomEquiv x A).val =
        pointFatJoinCylinder T ≫ (comparison.app T ≫ b).right :=
      fatEquiv_onCylinder T x _
    have hcomp : pointFatJoinCylinder T ≫ (comparison.app T).right = cylinderToPrefixJoin T :=
      pointFatJoinComparison_onCylinder T
    rw [hA, Under.comp_right, reassoc_of% hcomp]
    have hn := cylinderToPrefixJoin_naturality j
    rw [cylinderToPrefixJoin_stdSimplex] at hn
    exact (reassoc_of% hn) b.right
  simpa only [Category.assoc, SSet.yonedaEquiv_comp, j, Equiv.apply_symm_apply, A, c] using
    congrArg SSet.yonedaEquiv hj

private abbrev coherentEnd (T : SSet.{u}) (b : Bool) : T ⟶ T ⊗ coherentIso.{u} :=
  lift (𝟙 T) (SSet.const (if b then coherentIso.x₁ else coherentIso.x₀))

private abbrev attachEnds (T : SSet.{u}) : T ⨿ T ⟶ T ⊗ coherentIso.{u} :=
  coprod.desc (coherentEnd T false) (coherentEnd T true)

private theorem const_coherent_ends_ne {T : SSet.{u}} (d : SimplexCategoryᵒᵖ) (a b : T.obj d) :
    (SSet.const coherentIso.x₀).app d a ≠ (SSet.const coherentIso.x₁).app d b := by
  intro h
  let v : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
  have h₀ := ConcreteCategory.congr_hom ((SSet.const (X := T) coherentIso.x₀).naturality v) a
  have h₁ := ConcreteCategory.congr_hom ((SSet.const (X := T) coherentIso.x₁).naturality v) b
  have hv := h₀.trans ((congrArg (coherentIso.map v) h).trans h₁.symm)
  have hvertex : coherentIso.x₀.{u} = coherentIso.x₁ := by
    simpa [SSet.const] using hv
  exact Bool.false_ne_true (congrArg (fun z : coherentIso.{u} _⦋0⦌ ↦
    WalkingIso.equivBool (z.obj 0)) hvertex)

private theorem mono_attachEnds (T : SSet.{u}) : Mono (attachEnds T) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  apply (mono_iff_injective _).2
  let V := (evaluation _ (Type u)).obj d
  let c := mapIsColimitOfPreservesOfIsColimit V _ _ (coprodIsCoprod T T)
  obtain ⟨hl, hr, hc⟩ := (Types.binaryCofan_isColimit_iff _).1 ⟨c⟩
  have exhaust (x : (T ⨿ T).obj d) :
      (∃ a, (coprod.inl : T ⟶ T ⨿ T).app d a = x) ∨
        (∃ a, (coprod.inr : T ⟶ T ⨿ T).app d a = x) := by
    have hu : Set.range ((coprod.inl : T ⟶ T ⨿ T).app d) ∪
        Set.range ((coprod.inr : T ⟶ T ⨿ T).app d) = Set.univ := hc.sup_eq_top
    exact (Set.mem_union _ _ _).1 (by rw [hu]; trivial)
  have onLeft (x : T.obj d) : (attachEnds T).app d ((coprod.inl : T ⟶ T ⨿ T).app d x) =
      (x, (SSet.const coherentIso.x₀).app d x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inl_desc (coherentEnd T false) _) d) x
  have onRight (x : T.obj d) : (attachEnds T).app d ((coprod.inr : T ⟶ T ⨿ T).app d x) =
      (x, (SSet.const coherentIso.x₁).app d x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inr_desc _ (coherentEnd T true)) d) x
  intro a b h
  rcases exhaust a with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases exhaust b with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [onLeft, onLeft] at h
    exact congrArg ((coprod.inl : T ⟶ T ⨿ T).app d) (Prod.ext_iff.1 h).1
  · rw [onLeft, onRight] at h
    exact (const_coherent_ends_ne d x y (Prod.ext_iff.1 h).2).elim
  · rw [onRight, onLeft] at h
    exact (const_coherent_ends_ne d y x (Prod.ext_iff.1 h.symm).2).elim
  · rw [onRight, onRight] at h
    exact congrArg ((coprod.inr : T ⟶ T ⨿ T).app d) (Prod.ext_iff.1 h).1

private def fatBinaryCofan (T : SSet.{u}) :
    IsColimit (BinaryCofan.mk (fat.map (coprod.inl : T ⟶ T ⨿ T)) (fat.map coprod.inr)) := by
  let : PreservesColimitsOfSize.{0,0} fat.{u} := pointFatJoinUnderLeft_preservesColimits
  exact mapIsColimitOfPreservesOfIsColimit fat _ _ (coprodIsCoprod T T)

private def ordinaryBinaryCofan (T : SSet.{u}) :
    IsColimit (BinaryCofan.mk (ordinary.map (coprod.inl : T ⟶ T ⨿ T)) (ordinary.map coprod.inr)) := by
  let : PreservesColimitsOfShape (Discrete WalkingPair) ordinary.{u} :=
    simplicialJoinUnderLeft_preservesColimitsOfShape point _
  exact mapIsColimitOfPreservesOfIsColimit ordinary _ _ (coprodIsCoprod T T)

private theorem mono_fat_map_right {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Mono (fat.map f).right := mono_pointFatJoinMap_of_mono f

private theorem mono_ordinary_map_right {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Mono (ordinary.map f).right := simplicialJoin_map_mono (𝟙 point) f

set_option maxHeartbeats 600000 in
private theorem compare_coherent_cylinders {T X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) {f g : T ⟶ joinExtensions (SSet.const x : point.{u} ⟶ X)}
    (H : T ⊗ coherentIso.{u} ⟶ fixedSourceArrows x)
    (h₀ : coherentEnd T false ≫ H = f ≫ pointUndercategoryToFixedSourceArrows x)
    (h₁ : coherentEnd T true ≫ H = g ≫ pointUndercategoryToFixedSourceArrows x) :
    ∃ H' : T ⊗ coherentIso.{u} ⟶ joinExtensions (SSet.const x : point.{u} ⟶ X),
      coherentEnd T false ≫ H' = f ∧ coherentEnd T true ≫ H' = g := by
  let Z := T ⊗ coherentIso.{u}
  let e := attachEnds T
  let : Mono e := mono_attachEnds T
  let p₀ := (ordinaryEquiv T x).symm f
  let p₁ := (ordinaryEquiv T x).symm g
  let P := BinaryCofan.mk p₀ p₁
  let endpoints := (ordinaryBinaryCofan T).desc P
  let cylinder := (fatEquiv Z x).symm H
  have hzero : fat.map (coherentEnd T false) ≫ cylinder = comparison.app T ≫ p₀ := by
    apply (fatEquiv T x).injective
    rw [fatEquiv_naturality, Equiv.apply_symm_apply, compare_test]
    exact h₀
  have hone : fat.map (coherentEnd T true) ≫ cylinder = comparison.app T ≫ p₁ := by
    apply (fatEquiv T x).injective
    rw [fatEquiv_naturality, Equiv.apply_symm_apply, compare_test]
    exact h₁
  have hP₀ : ordinary.map (coprod.inl : T ⟶ T ⨿ T) ≫ endpoints = p₀ :=
    (ordinaryBinaryCofan T).fac P ⟨WalkingPair.left⟩
  have hP₁ : ordinary.map (coprod.inr : T ⟶ T ⨿ T) ≫ endpoints = p₁ :=
    (ordinaryBinaryCofan T).fac P ⟨WalkingPair.right⟩
  have he₀ : (coprod.inl : T ⟶ T ⨿ T) ≫ e = coherentEnd T false := coprod.inl_desc _ _
  have he₁ : (coprod.inr : T ⟶ T ⨿ T) ≫ e = coherentEnd T true := coprod.inr_desc _ _
  have compareLeg (i : T ⟶ T ⨿ T) (j : T ⟶ Z) (q : ordinary.obj T ⟶ vertexObject x)
      (he : i ≫ e = j) (hv : fat.map j ≫ cylinder = comparison.app T ≫ q)
      (hq : ordinary.map i ≫ endpoints = q) :
      fat.map i ≫ (fat.map e ≫ cylinder) = fat.map i ≫ (comparison.app (T ⨿ T) ≫ endpoints) :=
    calc
      _ = fat.map (i ≫ e) ≫ cylinder :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ cylinder) (fat.map_comp _ _).symm)
      _ = comparison.app T ≫ q := (congrArg (fun h ↦ fat.map h ≫ cylinder) he).trans hv
      _ = comparison.app T ≫ (ordinary.map i ≫ endpoints) := congrArg (comparison.app T ≫ ·) hq.symm
      _ = (comparison.app T ≫ ordinary.map i) ≫ endpoints := (Category.assoc _ _ _).symm
      _ = (fat.map i ≫ comparison.app (T ⨿ T)) ≫ endpoints :=
        congrArg (· ≫ endpoints) (comparison.naturality i).symm
      _ = _ := Category.assoc _ _ _
  have agree : fat.map e ≫ cylinder = comparison.app (T ⨿ T) ≫ endpoints := by
    apply (fatBinaryCofan T).hom_ext
    rintro ⟨j⟩
    cases j
    · exact compareLeg coprod.inl _ _ he₀ hzero hP₀
    · exact compareLeg coprod.inr _ _ he₁ hone hP₁
  let a := (fat.map e).right
  let b := (comparison.app (T ⨿ T)).right
  let u₀ := (comparison.app Z).right
  let v₀ := (ordinary.map e).right
  let m := pushout.desc u₀ v₀ (congrArg Under.Hom.right (comparison.naturality e))
  let t := pushout.desc cylinder.right endpoints.right (congrArg Under.Hom.right agree)
  let l := pushout.inr a b
  have hl : l ≫ m = v₀ := pushout.inr_desc _ _ _
  let : Mono (l ≫ m) := hl.symm ▸ mono_ordinary_map_right e
  let : Mono a := mono_fat_map_right e
  have hi : categoricalEquivalences (pushout.inl a b) :=
    categoricalEquivalences_of_isPushout_of_mono (IsPushout.of_hasPushout a b).flip
      (categoricalEquivalences_pointFatJoinComparison (T ⨿ T))
  have hm : categoricalEquivalences m := by
    apply categoricalEquivalences.of_precomp (pushout.inl a b) m hi
    rw [show pushout.inl a b ≫ m = u₀ from pushout.inl_desc _ _ _]
    exact categoricalEquivalences_pointFatJoinComparison Z
  let : (vertexObject x).right.Quasicategory := ‹X.Quasicategory›
  obtain ⟨k, hk⟩ := extends_across_categoricalEquivalence_relative m l hm t
  have hv : v₀ ≫ k = endpoints.right := by
    rw [← hl, hk]
    exact pushout.inr_desc _ _ _
  let c : ordinary.obj Z ⟶ vertexObject x := Under.homMk k (by
    rw [← Under.w (ordinary.map e), Category.assoc, hv]
    exact Under.w endpoints)
  have hc : ordinary.map e ≫ c = endpoints := by
    ext : 1
    exact hv
  refine ⟨ordinaryEquiv Z x c, ?_, ?_⟩
  · have hc₀ : ordinary.map (coherentEnd T false) ≫ c = p₀ := by
      rw [← he₀, ordinary.map_comp, Category.assoc, hc, hP₀]
    apply (ordinaryEquiv T x).symm.injective
    have hn := (simplicialJoinUnderLeftAdjunction point.{u}).homEquiv_naturality_left_symm
      (Y := vertexObject x) (coherentEnd T false) (ordinaryEquiv Z x c)
    exact hn.trans (congrArg (ordinary.map (coherentEnd T false) ≫ ·)
      ((ordinaryEquiv Z x).symm_apply_apply c) |>.trans hc₀)
  · have hc₁ : ordinary.map (coherentEnd T true) ≫ c = p₁ := by
      rw [← he₁, ordinary.map_comp, Category.assoc, hc, hP₁]
    apply (ordinaryEquiv T x).symm.injective
    have hn := (simplicialJoinUnderLeftAdjunction point.{u}).homEquiv_naturality_left_symm
      (Y := vertexObject x) (coherentEnd T true) (ordinaryEquiv Z x c)
    exact hn.trans (congrArg (ordinary.map (coherentEnd T true) ≫ ·)
      ((ordinaryEquiv Z x).symm_apply_apply c) |>.trans hc₁)

set_option maxHeartbeats 600000 in
private theorem approximate_fat_test {T X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) (a : T ⟶ fixedSourceArrows x) :
    ∃ (b : T ⟶ joinExtensions (SSet.const x : point.{u} ⟶ X))
      (H : T ⊗ coherentIso.{u} ⟶ fixedSourceArrows x),
      coherentEnd T false ≫ H = b ≫ pointUndercategoryToFixedSourceArrows x ∧
      coherentEnd T true ≫ H = a := by
  let A := (fat.obj T).right
  let B := (ordinary.obj T).right
  let f := (comparison.app T).right
  let u := (fat.obj T).hom
  let v := (ordinary.obj T).hom
  let : (vertexObject x).right.Quasicategory := ‹X.Quasicategory›
  let aa := (fatEquiv T x).symm a
  have hp : u ≫ f = v := Under.w (comparison.app T)
  let d := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp f
  let : Mono d.i := d.hi
  have hi : categoricalEquivalences d.i := by
    apply categoricalEquivalences.of_postcomp _ d.p (categoricalEquivalence_of_rlp_monomorphisms d.hp)
    rw [d.fac]
    exact categoricalEquivalences_pointFatJoinComparison T
  obtain ⟨c, hc⟩ := extends_of_mono_categoricalEquivalence d.i hi aa.right
  have secSq : CommSq (u ≫ d.i) v d.p (𝟙 B) := by
    constructor
    rw [Category.assoc, d.fac, hp, Category.comp_id]
  let : Mono v := SSet.stdSimplex.isTerminalObj₀.mono_from _
  let := d.hp v (show Mono v from inferInstance)
  let s := secSq.lift
  let bb : ordinary.obj T ⟶ vertexObject x := Under.homMk (s ≫ c) (by
    rw [← Category.assoc, secSq.fac_left, Category.assoc, hc]
    exact Under.w aa)
  let P : Under point.{u} := Under.mk (u ≫ d.i)
  let f₀ : fat.obj T ⟶ P := Under.homMk (f ≫ s) (by
    change u ≫ f ≫ s = u ≫ d.i
    rw [← Category.assoc, hp, secSq.fac_left])
  let f₁ : fat.obj T ⟶ P := Under.homMk d.i rfl
  let ep := (fatBinaryCofan T).desc (BinaryCofan.mk f₀ f₁)
  let Z := T ⊗ coherentIso.{u}
  let e := attachEnds T
  let : Mono e := mono_attachEnds T
  let π := fst T coherentIso
  let step := (fat.map e).right
  let : Mono step := mono_fat_map_right e
  let proj := (fat.map π).right ≫ f
  have lp₀ : (fat.map (coprod.inl : T ⟶ T ⨿ T)).right ≫ ep.right = f₀.right :=
    congrArg Under.Hom.right ((fatBinaryCofan T).fac (BinaryCofan.mk f₀ f₁) ⟨WalkingPair.left⟩)
  have lp₁ : (fat.map (coprod.inr : T ⟶ T ⨿ T)).right ≫ ep.right = f₁.right :=
    congrArg Under.Hom.right ((fatBinaryCofan T).fac (BinaryCofan.mk f₀ f₁) ⟨WalkingPair.right⟩)
  have sp₀ : f₀.right ≫ d.p = f := by
    change (f ≫ s) ≫ d.p = _
    rw [Category.assoc, secSq.fac_right, Category.comp_id]
  have sp₁ : f₁.right ≫ d.p = f := d.fac
  have projection₀ : fat.map (coprod.inl : T ⟶ T ⨿ T) ≫ fat.map e ≫ fat.map π = 𝟙 _ := by
    rw [← Category.assoc, ← fat.map_comp, show coprod.inl ≫ e = coherentEnd T false from coprod.inl_desc _ _,
      ← fat.map_comp, CartesianMonoidalCategory.lift_fst, fat.map_id]
  have projection₁ : fat.map (coprod.inr : T ⟶ T ⨿ T) ≫ fat.map e ≫ fat.map π = 𝟙 _ := by
    rw [← Category.assoc, ← fat.map_comp, show coprod.inr ≫ e = coherentEnd T true from coprod.inr_desc _ _,
      ← fat.map_comp, CartesianMonoidalCategory.lift_fst, fat.map_id]
  have agreeUnder :
      ep ≫ Under.homMk d.p (by rw [Category.assoc, d.fac, hp] : (u ≫ d.i) ≫ d.p = v) =
        fat.map e ≫ fat.map π ≫ comparison.app T := by
    apply (fatBinaryCofan T).hom_ext
    rintro ⟨j⟩
    cases j
    · ext : 1
      change (fat.map (coprod.inl : T ⟶ T ⨿ T)).right ≫ ep.right ≫ d.p =
        (fat.map (coprod.inl : T ⟶ T ⨿ T)).right ≫ step ≫ (fat.map π).right ≫ f
      rw [reassoc_of% lp₀, sp₀]
      symm
      simpa only [Category.assoc, Under.comp_right, Under.id_right, Category.id_comp] using
        congrArg (fun k ↦ k.right ≫ f) projection₀
    · ext : 1
      change (fat.map (coprod.inr : T ⟶ T ⨿ T)).right ≫ ep.right ≫ d.p =
        (fat.map (coprod.inr : T ⟶ T ⨿ T)).right ≫ step ≫ (fat.map π).right ≫ f
      rw [reassoc_of% lp₁, sp₁]
      symm
      simpa only [Category.assoc, Under.comp_right, Under.id_right, Category.id_comp] using
        congrArg (fun k ↦ k.right ≫ f) projection₁
  have liftSq : CommSq ep.right step d.p proj :=
    ⟨congrArg Under.Hom.right agreeUnder⟩
  let := d.hp step (show Mono step from inferInstance)
  have pointLift : (fat.obj Z).hom ≫ liftSq.lift = u ≫ d.i := by
    rw [← Under.w (fat.map e), Category.assoc, liftSq.fac_left]
    exact Under.w ep
  let L : fat.obj Z ⟶ P := Under.homMk liftSq.lift pointLift
  let mapOut : P ⟶ vertexObject x := Under.homMk c (by
    change (u ≫ d.i) ≫ c = _
    rw [Category.assoc, hc]
    exact Under.w aa)
  let test := L ≫ mapOut
  have underlying₀ : fat.map (coherentEnd T false) ≫ L = f₀ := by
    have h : fat.map e ≫ L = ep := by
      ext : 1
      exact liftSq.fac_left
    have he₀ : (coprod.inl : T ⟶ T ⨿ T) ≫ e = coherentEnd T false := coprod.inl_desc _ _
    rw [← he₀, fat.map_comp, Category.assoc, h]
    exact (fatBinaryCofan T).fac (BinaryCofan.mk f₀ f₁) ⟨WalkingPair.left⟩
  have underlying₁ : fat.map (coherentEnd T true) ≫ L = f₁ := by
    have h : fat.map e ≫ L = ep := by
      ext : 1
      exact liftSq.fac_left
    have he₁ : (coprod.inr : T ⟶ T ⨿ T) ≫ e = coherentEnd T true := coprod.inr_desc _ _
    rw [← he₁, fat.map_comp, Category.assoc, h]
    exact (fatBinaryCofan T).fac (BinaryCofan.mk f₀ f₁) ⟨WalkingPair.right⟩
  let b := ordinaryEquiv T x bb
  refine ⟨b, fatEquiv Z x test, ?_, ?_⟩
  · have hb : fatEquiv T x (comparison.app T ≫ bb) =
        b ≫ pointUndercategoryToFixedSourceArrows x := by
      have ht := compare_test x b
      rw [show (ordinaryEquiv T x).symm b = bb from (ordinaryEquiv T x).symm_apply_apply bb] at ht
      exact ht
    have h : fat.map (coherentEnd T false) ≫ test = comparison.app T ≫ bb := by
      rw [show test = L ≫ mapOut from rfl, ← Category.assoc, underlying₀]
      ext : 1
      exact Category.assoc f s c
    rw [← fatEquiv_naturality, h, hb]
    rfl
  · have h : fat.map (coherentEnd T true) ≫ test = aa := by
      rw [show test = L ≫ mapOut from rfl, ← Category.assoc, underlying₁]
      ext : 1
      exact hc
    rw [← fatEquiv_naturality, h, Equiv.apply_symm_apply]

/-- The ordinary undercategory of a vertex is categorically equivalent,
via the canonical comparison, to the actual fixed-source arrow space. -/
theorem categoricalEquivalences_pointUndercategoryToFixedSourceArrows
    {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    categoricalEquivalences (pointUndercategoryToFixedSourceArrows x) := by
  let U := joinExtensions (SSet.const x : point.{u} ⟶ X)
  let V := fixedSourceArrows x
  let f := pointUndercategoryToFixedSourceArrows x
  let : U.Quasicategory := quasicategory_joinExtensions (SSet.const x)
  let : InnerFibration (fixedSourceArrowsTarget x) :=
    ⟨leftFibrations_le_innerFibrations _ (leftFibrations_fixedSourceArrowsTarget x)⟩
  let : V.Quasicategory := SSet.quasicategory_of_innerFibration (fixedSourceArrowsTarget x)
  apply (categoricalEquivalences_iff_postcomposition f).2
  intro T
  constructor
  · intro a b h
    obtain ⟨a', rfl⟩ := functionSpaceIsoClass_surjective T U a
    obtain ⟨b', rfl⟩ := functionSpaceIsoClass_surjective T U b
    rw [post_functionSpaceIsoClass, post_functionSpaceIsoClass] at h
    obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
    obtain ⟨H', h₀', h₁'⟩ := compare_coherent_cylinders x H h₀ h₁
    exact functionSpaceIsoClass_eq_of_coherentCylinder H' h₀' h₁'
  · intro a
    obtain ⟨a', rfl⟩ := functionSpaceIsoClass_surjective T V a
    obtain ⟨b, H, h₀, h₁⟩ := approximate_fat_test x a'
    refine ⟨functionSpaceIsoClass b, ?_⟩
    rw [post_functionSpaceIsoClass]
    exact functionSpaceIsoClass_eq_of_coherentCylinder H h₀ h₁

end

end LeanFormalizations.Quasicategories
