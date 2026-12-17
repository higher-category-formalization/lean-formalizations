module

public import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Strictification of a left-fibration cap

The proof of [Hebestreit–Heuts–Ruit, Corollary 5.7](https://arxiv.org/pdf/2111.00069#page=27)
replaces an approximate cap by the simplices whose restrictions over the attaching subcomplex lie
in the prescribed overlap. A relative deformation adjusts each left-horn lift to meet
that condition. This construction starts with the left-anodyne overlap embedding.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The simplices of `G` all of whose restrictions in `R` lie in `E`. -/
@[expose] def strictCapSubcomplex {G : SSet.{u}} (R : G.Subcomplex)
    (E : R.toSSet.Subcomplex) : G.Subcomplex where
  obj d := {x | ∀ (e : SimplexCategoryᵒᵖ) (α : d ⟶ e) (h : G.map α x ∈ R.obj e),
    (⟨G.map α x, h⟩ : R.toSSet.obj e) ∈ E.obj e}
  map g x hx e α h := by
    have h' : G.map (g ≫ α) x ∈ R.obj e := by
      simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using h
    simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using hx e (g ≫ α) h'

private theorem range_le_strictCapSubcomplex {T G : SSet.{u}} {R : G.Subcomplex}
    {E : R.toSSet.Subcomplex} (k : T ⟶ G)
    (hk : ∀ d (x : T.obj d) (h : k.app d x ∈ R.obj d), (⟨k.app d x, h⟩ : R.toSSet.obj d) ∈ E.obj d) :
    Subcomplex.range k ≤ strictCapSubcomplex R E := by
  rintro d _ ⟨x, rfl⟩ e α h
  have hnat : k.app e (T.map α x) = G.map α (k.app d x) :=
    ConcreteCategory.congr_hom (k.naturality α) x
  have h' := hk e (T.map α x) (hnat ▸ h)
  convert h' using 1
  exact Subtype.ext hnat.symm

/-- The strict cap restricts to precisely `E` along the inclusion of `R`. -/
theorem strictCapSubcomplex_preimage {G : SSet.{u}} (R : G.Subcomplex)
    (E : R.toSSet.Subcomplex) :
    (strictCapSubcomplex R E).preimage R.ι = E := by
  ext d x
  constructor
  · intro hx
    have h := hx d (𝟙 d) (by simp)
    simp at h
    exact h
  · intro hx d' α h
    exact E.map α hx

private theorem isPullback_subcomplex_preimage {G S : SSet.{u}} (A : S.Subcomplex) (p : G ⟶ S) :
    IsPullback (A.fromPreimage p) (A.preimage p).ι A.ι p := by
  refine IsPullback.of_isLimit' ⟨A.fromPreimage_ι p⟩ ?_
  have hr (s : PullbackCone A.ι p) : Subcomplex.range s.snd ≤ A.preimage p := by
    rintro d _ ⟨x, rfl⟩
    change p.app d (s.snd.app d x) ∈ A.obj d
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition d) x
    change (s.fst.app d x).val = p.app d (s.snd.app d x) at h
    rw [← h]
    exact (s.fst.app d x).property
  apply PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift s.snd (hr s))
  · intro s
    apply (cancel_mono A.ι).1
    rw [Category.assoc, Subcomplex.fromPreimage_ι, Subcomplex.lift_ι_assoc, s.condition]
  · intro s
    exact Subcomplex.lift_ι _ _
  · intro s m _ hm
    apply (cancel_mono (A.preimage p).ι).1
    rw [hm, Subcomplex.lift_ι]

/-- A left-anodyne map between left fibrations over `S` has a strict retraction
and a relative simplicial homotopy from the identity to the retraction composite,
all over `S`. -/
theorem exists_relativeDeformationRetraction_of_leftAnodyne {E R S : SSet.{u}}
    {i : E ⟶ R} (hi : leftAnodyneExtensions i) {p : E ⟶ S} {q : R ⟶ S}
    (hp : leftFibrations p) (hq : leftFibrations q) (h : i ≫ q = p) :
    ∃ (r : R ⟶ E) (H : R ⊗ Δ[1] ⟶ R),
      i ≫ r = 𝟙 E ∧ r ≫ p = q ∧ SSet.ι₀ ≫ H = 𝟙 R ∧ SSet.ι₁ ≫ H = r ≫ i ∧
      (i ▷ Δ[1]) ≫ H = fst E Δ[1] ≫ i ∧ H ≫ q = fst R Δ[1] ≫ q := by
  have sq : CommSq (𝟙 E) i p q := ⟨by simpa using h.symm⟩
  obtain ⟨f⟩ := ((hi _ hp).sq_hasLift sq).exists_lift
  let r := f.l
  have hr : i ≫ r = 𝟙 E := f.fac_left
  have hq' : (r ≫ i) ≫ q = q := by rw [Category.assoc, h, f.fac_right]
  let j : (∂Δ[1] : SSet.{u}) ⟶ Δ[1] := (boundary 1).ι
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  let b := boundaryOneFamily (𝟙 R) (r ≫ i)
  let side := fst E Δ[1] ≫ i
  have compat : (i ▷ (∂Δ[1] : SSet.{u})) ≫ b = (E ◁ j) ≫ side := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, z⟩
    have hri : i ≫ r ≫ i = i := by rw [← Category.assoc, hr, Category.id_comp]
    change (if stdSimplex.asOrderHom z.1 0 = 0 then i.app d a else (i ≫ r ≫ i).app d a) = i.app d a
    rw [hri, ite_self]
  let top := pp.isPushout.desc b side compat
  have hs : CommSq top pp.ι q (fst R Δ[1] ≫ q) := ⟨by
    apply pp.isPushout.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨a, z⟩
      change q.app d (if stdSimplex.asOrderHom z.1 0 = 0 then a else (r ≫ i).app d a) = q.app d a
      split
      · rfl
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hq' d) a
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι]
      change (fst E Δ[1] ≫ i) ≫ q = (i ▷ Δ[1]) ≫ fst R Δ[1] ≫ q
      rw [Category.assoc, whiskerRight_fst_assoc]⟩
  have hpp : leftAnodyneExtensions pp.ι := by
    intro X Y f hf
    rw [HasLiftingProperty.iff_of_arrow_iso_left
      (show Arrow.mk pp.ι ≅ Arrow.mk pp.flipTensor.ι from
        Arrow.isoMk (Iso.refl _) (β_ _ _))]
    exact leftAnodyneExtensions_cartesianPushoutProduct hi pp.flipTensor f hf
  obtain ⟨fill⟩ := ((hpp _ hq).sq_hasLift hs).exists_lift
  have hb : (R ◁ (boundary 1).ι) ≫ fill.l = b := by
    change ((curriedTensor SSet.{u}).obj R).map (boundary 1).ι ≫ fill.l = b
    rw [← pp.inl_ι, Category.assoc, fill.fac_left, pp.isPushout.inl_desc]
  have he (v : Fin 2) :
      lift (𝟙 R) (SSet.const (stdSimplex.obj₀Equiv.symm v)) ≫ fill.l =
        if v = 0 then 𝟙 R else r ≫ i := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    let z : (R ⊗ (∂Δ[1] : SSet.{u})).obj d := (a, boundaryEndpointSimplex v)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hb d) z).trans
      (boundaryOneFamily_app_endpoint _ _ v a)
  refine ⟨r, fill.l, hr, f.fac_right, he 0, he 1, ?_, fill.fac_right⟩
  change ((curriedTensor SSet.{u}).map i).app Δ[1] ≫ fill.l = side
  rw [← pp.inr_ι, Category.assoc, fill.fac_left, pp.isPushout.inr_desc]

private theorem initialEndpoint_whisker (X : SSet.{u}) :
    X ◁ stdSimplex.δ (1 : Fin 2) = fst X (Δ[0] : SSet.{u}) ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem extend_from_initial_endpoint {D G S : SSet.{u}} (T : D.Subcomplex)
    {p : G ⟶ S} (hp : leftFibrations p) (k : D ⟶ G) (H : T.toSSet ⊗ Δ[1] ⟶ G)
    (h₀ : SSet.ι₀ ≫ H = T.ι ≫ k)
    (hS : H ≫ p = fst T.toSSet Δ[1] ≫ T.ι ≫ k ≫ p) :
    ∃ M : D ⊗ Δ[1] ⟶ G, SSet.ι₀ ≫ M = k ∧
      (T.ι ▷ Δ[1]) ≫ M = H ∧ M ≫ p = fst D Δ[1] ≫ k ≫ p := by
  let d := stdSimplex.δ (1 : Fin 2)
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) T.ι d
  let start := fst D Δ[0] ≫ k
  have w : (T.ι ▷ Δ[0]) ≫ start = (T.toSSet ◁ d) ≫ H := by
    dsimp only [start, d]
    rw [whiskerRight_fst_assoc, initialEndpoint_whisker, Category.assoc, h₀]
  let boundary := pp.isPushout.desc start H w
  have sq : CommSq boundary pp.ι p (fst D Δ[1] ≫ k ≫ p) := ⟨by
    apply pp.isPushout.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      change start ≫ p = (D ◁ stdSimplex.δ (1 : Fin 2)) ≫ fst D Δ[1] ≫ k ≫ p
      rw [whiskerLeft_fst_assoc]
      exact Category.assoc _ _ _
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι]
      change H ≫ p = (T.ι ▷ Δ[1]) ≫ fst D Δ[1] ≫ k ≫ p
      rw [whiskerRight_fst_assoc, hS]⟩
  have liftP := leftAnodyneExtensions_cartesianPushoutProduct
    leftAnodyneExtensions_initialEndpoint pp p hp
  obtain ⟨fill⟩ := (liftP.sq_hasLift sq).exists_lift
  have hstart : (D ◁ d) ≫ fill.l = start := by
    change ((curriedTensor SSet).obj D).map d ≫ fill.l = start
    rw [← pp.inl_ι, Category.assoc, fill.fac_left, pp.isPushout.inl_desc]
  have hside : (T.ι ▷ Δ[1]) ≫ fill.l = H := by
    change ((curriedTensor SSet).map T.ι).app Δ[1] ≫ fill.l = H
    rw [← pp.inr_ι, Category.assoc, fill.fac_left, pp.isPushout.inr_desc]
  have h₀' : SSet.ι₀ ≫ fill.l = k := by
    change (D ◁ stdSimplex.δ (1 : Fin 2)) ≫ fill.l = fst D Δ[0] ≫ k at hstart
    rw [initialEndpoint_whisker, Category.assoc] at hstart
    let sectionMap : D ⟶ D ⊗ Δ[0] := lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D)
    have hsection : sectionMap ≫ fst D Δ[0] = 𝟙 D := lift_fst _ _
    simpa only [← Category.assoc, hsection, Category.id_comp] using congrArg (sectionMap ≫ ·) hstart
  exact ⟨fill.l, h₀', hside, fill.fac_right⟩

private theorem leftFibrations_strictCap {S G : SSet.{u}} (A : S.Subcomplex) {p : G ⟶ S}
    (hp : leftFibrations p) (E : (A.preimage p).toSSet.Subcomplex)
    (hE : leftFibrations (E.ι ≫ A.fromPreimage p)) (hi : leftAnodyneExtensions E.ι) :
    leftFibrations ((strictCapSubcomplex (A.preimage p) E).ι ≫ p) := by
  let R := A.preimage p
  let F := strictCapSubcomplex R E
  obtain ⟨r, H, _, _, h₀, h₁, hrel, hS⟩ :=
    exists_relativeDeformationRetraction_of_leftAnodyne hi hE
      (leftFibrations.of_isPullback (isPullback_subcomplex_preimage A p).flip hp) rfl
  intro K L j hj
  rcases hj with @⟨n, i, hi⟩
  let P := horn.{u} (n + 1) i
  let D : SSet.{u} := Δ[n + 1]
  refine ⟨fun {u v} sq ↦ ?_⟩
  have sqG : CommSq (u ≫ F.ι) P.ι p v := ⟨by rw [Category.assoc, sq.w]⟩
  obtain ⟨fill⟩ := ((hp _ (.intro i hi)).sq_hasLift sqG).exists_lift
  let k := fill.l
  -- Move the part of `k` over `A`, keeping the given horn fixed.
  let U := R.preimage k
  let T := P ⊔ U
  let onU := R.fromPreimage k
  let a : P.toSSet ⟶ T.toSSet := Subcomplex.homOfLE le_sup_left
  let b : U.toSSet ⟶ T.toSSet := Subcomplex.homOfLE le_sup_right
  let W := P ⊓ U
  let c : W.toSSet ⟶ P.toSSet := Subcomplex.homOfLE inf_le_left
  let d : W.toSSet ⟶ U.toSSet := Subcomplex.homOfLE inf_le_right
  have hP : IsPushout c d a b :=
    Subcomplex.BicartSq.isPushout (⟨rfl, rfl⟩ : Subcomplex.BicartSq W P U T)
  have hW : d ≫ onU ≫ R.ι = c ≫ u ≫ F.ι := by
    rw [Subcomplex.fromPreimage_ι, ← Category.assoc, ← fill.fac_left, ← Category.assoc]
    rfl
  have hd : Subcomplex.range (d ≫ onU) ≤ E := by
    rw [← strictCapSubcomplex_preimage R E, ← Subcomplex.image_le_iff,
      ← Subcomplex.range_comp, Category.assoc, hW]
    rintro k _ ⟨x, rfl⟩
    exact ((c ≫ u).app k x).property
  let wE := Subcomplex.lift (d ≫ onU) hd
  let initialP := fst P.toSSet Δ[1] ≫ P.ι ≫ k
  let movingU := (onU ▷ (Δ[1] : SSet.{u})) ≫ H ≫ R.ι
  have w : (c ▷ Δ[1]) ≫ initialP = (d ▷ Δ[1]) ≫ movingU := by
    change (c ▷ Δ[1]) ≫ fst P.toSSet Δ[1] ≫ P.ι ≫ k =
      (d ▷ Δ[1]) ≫ (onU ▷ Δ[1]) ≫ H ≫ R.ι
    rw [whiskerRight_fst_assoc, ← comp_whiskerRight_assoc,
      ← Subcomplex.lift_ι (d ≫ onU) hd, comp_whiskerRight_assoc, reassoc_of% hrel,
      whiskerRight_fst_assoc, Subcomplex.lift_ι_assoc, Category.assoc d onU R.ι, hW,
      fill.fac_left]
  have hPT := hP.map ((curriedTensor SSet).flip.obj (Δ[1] : SSet.{u}))
  let N := hPT.desc initialP movingU w
  have haN : (a ▷ Δ[1]) ≫ N = initialP := hPT.inl_desc _ _ _
  have hbN : (b ▷ Δ[1]) ≫ N = movingU := hPT.inr_desc _ _ _
  have hN₀ : SSet.ι₀ ≫ N = T.ι ≫ k := by
    apply hP.hom_ext
    · rw [← SSet.ι₀_comp_assoc, haN, SSet.ι₀_fst_assoc,
        ← Category.assoc, Subcomplex.homOfLE_ι]
    · rw [← SSet.ι₀_comp_assoc, hbN, ← Category.assoc b T.ι,
        show b ≫ T.ι = U.ι from rfl]
      change SSet.ι₀ ≫ (onU ▷ Δ[1]) ≫ H ≫ R.ι = U.ι ≫ k
      rw [SSet.ι₀_comp_assoc, reassoc_of% h₀, Subcomplex.fromPreimage_ι]
  have hNS : N ≫ p = fst T.toSSet Δ[1] ≫ T.ι ≫ k ≫ p := by
    apply hPT.hom_ext
    · change (a ▷ Δ[1]) ≫ N ≫ p = (a ▷ Δ[1]) ≫ fst T.toSSet Δ[1] ≫ T.ι ≫ k ≫ p
      rw [← Category.assoc (a ▷ Δ[1]) N, haN, whiskerRight_fst_assoc,
        Subcomplex.homOfLE_ι_assoc]
      simp [initialP, Category.assoc]
    · change (b ▷ Δ[1]) ≫ N ≫ p = (b ▷ Δ[1]) ≫ fst T.toSSet Δ[1] ≫ T.ι ≫ k ≫ p
      rw [← Category.assoc (b ▷ Δ[1]) N, hbN, whiskerRight_fst_assoc,
        Subcomplex.homOfLE_ι_assoc]
      change ((onU ▷ Δ[1]) ≫ H ≫ R.ι) ≫ p = fst U.toSSet Δ[1] ≫ U.ι ≫ k ≫ p
      rw [Category.assoc, Category.assoc, ← A.fromPreimage_ι, ← Category.assoc H,
        hS, Category.assoc, whiskerRight_fst_assoc, A.fromPreimage_ι,
        Subcomplex.fromPreimage_ι_assoc]
  obtain ⟨M, _, hM, hproj⟩ := extend_from_initial_endpoint T hp k N hN₀ hNS
  let k' := (SSet.ι₁ : D ⟶ D ⊗ Δ[1]) ≫ M
  have hrestrict (V : D.Subcomplex) {iV : V.toSSet ⟶ T.toSSet}
      (hiV : iV ≫ T.ι = V.ι) : V.ι ≫ k' = SSet.ι₁ ≫ (iV ▷ Δ[1]) ≫ N := by
    change V.ι ≫ SSet.ι₁ ≫ M = _
    rw [← SSet.ι₁_comp_assoc, ← hiV, comp_whiskerRight_assoc, hM]
  have hU := hrestrict U (Subcomplex.homOfLE_ι (le_sup_right : U ≤ T))
  rw [hbN] at hU
  change U.ι ≫ k' = SSet.ι₁ ≫ (onU ▷ Δ[1]) ≫ H ≫ R.ι at hU
  rw [SSet.ι₁_comp_assoc, reassoc_of% h₁] at hU
  have hP' := hrestrict P (Subcomplex.homOfLE_ι (le_sup_left : P ≤ T))
  rw [haN] at hP'
  change P.ι ≫ k' = SSet.ι₁ ≫ fst P.toSSet Δ[1] ≫ P.ι ≫ k at hP'
  rw [SSet.ι₁_fst_assoc, fill.fac_left] at hP'
  have hproj' : k' ≫ p = v := by
    change (SSet.ι₁ ≫ M) ≫ p = v
    rw [Category.assoc, hproj, SSet.ι₁_fst_assoc, fill.fac_right]
  -- The final endpoint lands in `E` over `A`, and naturality tests every restriction.
  have hk' : Subcomplex.range k' ≤ F := by
    apply range_le_strictCapSubcomplex k'
    intro e x hx
    have hxU : x ∈ U.obj e := by
      change p.app e (k.app e x) ∈ A.obj e
      change p.app e (k'.app e x) ∈ A.obj e at hx
      have hcomp := ConcreteCategory.congr_hom
        (NatTrans.congr_app (fill.fac_right.trans hproj'.symm) e) x
      exact hcomp ▸ hx
    let y : U.toSSet.obj e := ⟨x, hxU⟩
    have hy := ConcreteCategory.congr_hom (NatTrans.congr_app hU e) y
    change k'.app e x = ((onU ≫ r).app e y).val.val at hy
    have hval : (⟨k'.app e x, hx⟩ : R.toSSet.obj e) = ((onU ≫ r).app e y).val := Subtype.ext hy
    rw [hval]
    exact ((onU ≫ r).app e y).property
  let l := Subcomplex.lift k' hk'
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply (cancel_mono F.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, hP']
  · exact (Subcomplex.lift_ι_assoc _ _ _).trans hproj'

/-- Strictify a left-fibration cap once the left-anodyne overlap embedding
from HHR Corollary 5.7 is supplied. The resulting subcomplex is a left fibration
and its pullback along `A.ι` is the prescribed overlap, with its original map
into `G`. -/
theorem exists_leftFibration_strictCap {S G : SSet.{u}} (A : S.Subcomplex) {p : G ⟶ S}
    (hp : leftFibrations p) (E : (A.preimage p).toSSet.Subcomplex)
    (hE : leftFibrations (E.ι ≫ A.fromPreimage p)) (hi : leftAnodyneExtensions E.ι) :
    let F := strictCapSubcomplex (A.preimage p) E
    ∃ j : E.toSSet ⟶ F.toSSet,
      leftFibrations (F.ι ≫ p) ∧ j ≫ F.ι = E.ι ≫ (A.preimage p).ι ∧
      IsPullback j (E.ι ≫ A.fromPreimage p) (F.ι ≫ p) A.ι := by
  let R := A.preimage p
  let F := strictCapSubcomplex R E
  have hEq : F.preimage R.ι = E := strictCapSubcomplex_preimage R E
  obtain ⟨j, hs⟩ : ∃ j : E.toSSet ⟶ F.toSSet, IsPullback j E.ι F.ι R.ι := by
    rw [← hEq]
    exact ⟨F.fromPreimage R.ι, isPullback_subcomplex_preimage F R.ι⟩
  exact ⟨j, leftFibrations_strictCap A hp E hE hi, hs.w,
    hs.paste_vert (isPullback_subcomplex_preimage A p).flip⟩

end LeanFormalizations.Quasicategories
