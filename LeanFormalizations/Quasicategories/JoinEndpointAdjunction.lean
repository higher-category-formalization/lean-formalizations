module

public import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
public import Mathlib.CategoryTheory.Comma.Over.Pullback
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Maps over the interval into a simplicial join

A simplex over `Δ[1]` has an initial block over 0 and a final block over 1, either of
which can be empty. Use these blocks to extend prescribed maps on the two endpoint
fibers, including on simplices not contained in either fiber. This is the thin-join
universal property used for the comparison before HTT Proposition 4.2.1.2
([April 2017, printed p. 240](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec2-decomposition.tex#L26-L30)).
The cut induction and pure-simplex factorization are from `SimplicialJoinQuasicategory`;
the simplexwise assembly uses the same Yoneda argument as `SimplicialJoinRecognition`.
-/

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories.JoinEndpoint

open SSet
noncomputable section

private abbrev zero := (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
private abbrev one := (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])

variable {K X Y T U : SSet.{u}} (p : K ⟶ Δ[1])
private abbrev p₀ := pullback.fst p zero
private abbrev p₁ := pullback.fst p one

private theorem comp_zero {A : SSet.{u}} (m : A ⟶ Δ[0]) : m ≫ zero = endpoint A 0 := by
  rw [show zero.{u} = _ from stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem comp_one {A : SSet.{u}} (m : A ⟶ Δ[0]) : m ≫ one = endpoint A 1 := by
  rw [show one.{u} = _ from stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem zero_grade : p₀ p ≫ p = endpoint _ 0 := by
  rw [pullback.condition, comp_zero]

private theorem one_grade : p₁ p ≫ p = endpoint _ 1 := by
  rw [pullback.condition, comp_one]

private def atZero (a : T ⟶ K) (h : a ≫ p = endpoint _ 0) : T ⟶ pullback p zero :=
  pullback.lift a (stdSimplex.isTerminalObj₀.from _) (by
    rw [h, show zero.{u} = _ from stdSimplex.δ_one_eq_const, SSet.comp_const])

private def atOne (a : T ⟶ K) (h : a ≫ p = endpoint _ 1) : T ⟶ pullback p one :=
  pullback.lift a (stdSimplex.isTerminalObj₀.from _) (by
    rw [h, show one.{u} = _ from stdSimplex.δ_zero_eq_const, SSet.comp_const])

variable (f : pullback p zero ⟶ X) (g : pullback p one ⟶ Y)

-- Specifying all pure restrictions makes the condition stable even when a simplex
-- operator takes a mixed simplex entirely into one block.
private structure Labels (a : T ⟶ K) (s : T ⟶ simplicialJoin X Y) : Prop where
  grade : s ≫ color X Y = a ≫ p
  left : ∀ {k} (b : Δ[k] ⟶ T) (x : Δ[k] ⟶ pullback p zero), b ≫ a = x ≫ p₀ p →
    b ≫ s = x ≫ f ≫ simplicialJoinInl X Y
  right : ∀ {k} (b : Δ[k] ⟶ T) (y : Δ[k] ⟶ pullback p one), b ≫ a = y ≫ p₁ p →
    b ≫ s = y ≫ g ≫ simplicialJoinInr X Y

variable {p f g}

private theorem Labels.precomp {a : T ⟶ K} {s : T ⟶ simplicialJoin X Y}
    (h : Labels p f g a s) (j : U ⟶ T) : Labels p f g (j ≫ a) (j ≫ s) where
  grade := by simp only [Category.assoc, h.grade]
  left b x e := by simpa only [Category.assoc] using h.left (b ≫ j) x (by simpa only [Category.assoc] using e)
  right b y e := by simpa only [Category.assoc] using h.right (b ≫ j) y (by simpa only [Category.assoc] using e)

private theorem Labels.unique {a : T ⟶ K} {s t : T ⟶ simplicialJoin X Y}
    (hs : Labels p f g a s) (ht : Labels p f g a t) : s = t := by
  apply color_ext s t (hs.grade.trans ht.grade.symm)
  intro k b i hi
  rw [ht.grade, ← Category.assoc] at hi
  fin_cases i
  · let x := atZero p (b ≫ a) hi
    have hx : b ≫ a = x ≫ p₀ p := (pullback.lift_fst _ _ _).symm
    exact (hs.left b x hx).trans (ht.left b x hx).symm
  · let y := atOne p (b ≫ a) hi
    have hy : b ≫ a = y ≫ p₁ p := (pullback.lift_fst _ _ _).symm
    exact (hs.right b y hy).trans (ht.right b y hy).symm

variable (p f g)

private theorem leftLabels (a : T ⟶ K) (ha : a ≫ p = endpoint _ 0) :
    ∃ s, Labels p f g a s := by
  let z := atZero p a ha
  have hz : z ≫ p₀ p = a := pullback.lift_fst _ _ _
  refine ⟨z ≫ f ≫ simplicialJoinInl X Y, ⟨?_, ?_, ?_⟩⟩
  · rw [Category.assoc, Category.assoc, inl_color, pre_endpoint, pre_endpoint, ha]
  · intro k b x hx
    have e : b ≫ z = x := (cancel_mono (p₀ p)).1 (by rw [Category.assoc, hz, hx])
    rw [← Category.assoc b, e]
  · intro k b y hy
    have e := congrArg (· ≫ p) hy
    rw [Category.assoc, ha, pre_endpoint, Category.assoc, one_grade, pre_endpoint] at e
    exact (endpoints_ne k e).elim

private theorem rightLabels (a : T ⟶ K) (ha : a ≫ p = endpoint _ 1) :
    ∃ s, Labels p f g a s := by
  let z := atOne p a ha
  have hz : z ≫ p₁ p = a := pullback.lift_fst _ _ _
  refine ⟨z ≫ g ≫ simplicialJoinInr X Y, ⟨?_, ?_, ?_⟩⟩
  · rw [Category.assoc, Category.assoc, inr_color, pre_endpoint, pre_endpoint, ha]
  · intro k b x hx
    have e := congrArg (· ≫ p) hx
    rw [Category.assoc, ha, pre_endpoint, Category.assoc, zero_grade, pre_endpoint] at e
    exact (endpoints_ne k e.symm).elim
  · intro k b y hy
    have e : b ≫ z = y := (cancel_mono (p₁ p)).1 (by rw [Category.assoc, hz, hy])
    rw [← Category.assoc b, e]

private theorem mixedLabels {m n : ℕ} (a : simplicialJoin (Δ[m] : SSet.{u}) Δ[n] ⟶ K)
    (ha : a ≫ p = color _ _) : ∃ s, Labels p f g a s := by
  let l := simplicialJoinInl (Δ[m] : SSet.{u}) Δ[n]
  let r := simplicialJoinInr (Δ[m] : SSet.{u}) Δ[n]
  let x := atZero p (l ≫ a) (by rw [Category.assoc, ha]; exact inl_color _ _)
  let y := atOne p (r ≫ a) (by rw [Category.assoc, ha]; exact inr_color _ _)
  have hx : x ≫ p₀ p = l ≫ a := pullback.lift_fst _ _ _
  have hy : y ≫ p₁ p = r ≫ a := pullback.lift_fst _ _ _
  let s := simplicialJoinBifunctor.map ((x ≫ f) ×ₘ (y ≫ g))
  refine ⟨s, ⟨?_, ?_, ?_⟩⟩
  · exact (simplicialJoinColor_naturality _ _).trans ha.symm
  · intro k b v hv
    have hc : b ≫ color _ _ = endpoint _ 0 := by
      rw [← ha, ← Category.assoc, hv, Category.assoc, zero_grade, pre_endpoint]
    obtain ⟨w, hw⟩ := pure_left b hc
    have e : w ≫ x = v := (cancel_mono (p₀ p)).1 (by rw [Category.assoc, hx, ← Category.assoc]; exact hw ▸ hv)
    rw [hw, Category.assoc, simplicialJoinInl_naturality, ← Category.assoc w, ← Category.assoc w, e, Category.assoc]
  · intro k b v hv
    have hc : b ≫ color _ _ = endpoint _ 1 := by
      rw [← ha, ← Category.assoc, hv, Category.assoc, one_grade, pre_endpoint]
    obtain ⟨w, hw⟩ := pure_right b hc
    have e : w ≫ y = v := (cancel_mono (p₁ p)).1 (by rw [Category.assoc, hy, ← Category.assoc]; exact hw ▸ hv)
    rw [hw, Category.assoc, simplicialJoinInr_naturality, ← Category.assoc w, ← Category.assoc w, e, Category.assoc]

private theorem simplexLabels {n : ℕ} (a : Δ[n] ⟶ K) : ∃! s, Labels p f g a s := by
  let d := a ≫ p ≫ (simplicialJoinStdIso 0 0).inv
  let P := fun k (v _ : Δ[k] ⟶ simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ↦
    ∀ t : Δ[k] ⟶ K, t ≫ p = v ≫ color Δ[0] Δ[0] → ∃ s, Labels p f g t s
  have h : P n d d := by
    apply sameColor_induction P _ _ _ d d rfl
    · intro k l _ t he
      rw [Category.assoc, inl_color, pre_endpoint] at he
      exact leftLabels p f g t he
    · intro k r _ t he
      rw [Category.assoc, inr_color, pre_endpoint] at he
      exact rightLabels p f g t he
    · intro m k l _ r _ t he
      let e := simplicialJoinStdIso.{u} m k
      have ht : (e.hom ≫ t) ≫ p = color _ _ := by
        rw [Category.assoc, he, splice, Category.assoc, ← Category.assoc e.hom, Iso.hom_inv_id, Category.id_comp]
        exact simplicialJoinColor_naturality l r
      obtain ⟨s, hs⟩ := mixedLabels p f g (e.hom ≫ t) ht
      exact ⟨e.inv ≫ s, by simpa only [Iso.inv_hom_id_assoc] using hs.precomp e.inv⟩
  obtain ⟨s, hs⟩ := h a (by simp only [d, color_point, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  exact ⟨s, hs, fun t ht ↦ ht.unique hs⟩

private def extend : K ⟶ simplicialJoin X Y where
  app d := TypeCat.ofHom fun z ↦ SSet.yonedaEquiv (simplexLabels p f g (SSet.yonedaEquiv.symm z)).exists.choose
  naturality := by
    rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ j
    apply ConcreteCategory.hom_ext
    intro z
    let a : Δ[n] ⟶ K := SSet.yonedaEquiv.symm z
    let b := j.unop
    change SSet.yonedaEquiv (simplexLabels p f g (SSet.yonedaEquiv.symm (K.map b.op z))).exists.choose =
      (simplicialJoin X Y).map b.op (SSet.yonedaEquiv (simplexLabels p f g a).exists.choose)
    rw [← SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_naturality]
    exact congrArg SSet.yonedaEquiv ((simplexLabels p f g _).exists.choose_spec.unique
      ((simplexLabels p f g a).exists.choose_spec.precomp _))

private theorem extend_simplex {n : ℕ} (a : Δ[n] ⟶ K) : Labels p f g a (a ≫ extend p f g) := by
  have eq : a ≫ extend p f g = (simplexLabels p f g a).exists.choose := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (simplexLabels p f g (SSet.yonedaEquiv.symm (SSet.yonedaEquiv a))).exists.choose = _
    rw [Equiv.symm_apply_apply]
  rw [eq]
  exact (simplexLabels p f g a).exists.choose_spec

private theorem hom_ext {A B : SSet.{u}} {h j : A ⟶ B} (test : ∀ {n} (s : Δ[n] ⟶ A), s ≫ h = s ≫ j) : h = j := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.surjective z
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  exact congrArg SSet.yonedaEquiv (test a)

private theorem extend_color : extend p f g ≫ simplicialJoinColor X Y = p := by
  apply hom_ext
  intro n a
  rw [← Category.assoc]
  exact (extend_simplex p f g a).grade

private theorem extend_inl : p₀ p ≫ extend p f g = f ≫ simplicialJoinInl X Y := by
  apply hom_ext
  intro n a
  rw [← Category.assoc]
  simpa only [Category.id_comp] using (extend_simplex p f g (a ≫ p₀ p)).left (𝟙 _) a (Category.id_comp _)

private theorem extend_inr : p₁ p ≫ extend p f g = g ≫ simplicialJoinInr X Y := by
  apply hom_ext
  intro n a
  rw [← Category.assoc]
  simpa only [Category.id_comp] using (extend_simplex p f g (a ≫ p₁ p)).right (𝟙 _) a (Category.id_comp _)

private theorem labelsId {s : K ⟶ simplicialJoin X Y} (hc : s ≫ simplicialJoinColor X Y = p)
    (hl : p₀ p ≫ s = f ≫ simplicialJoinInl X Y) (hr : p₁ p ≫ s = g ≫ simplicialJoinInr X Y) :
    Labels p f g (𝟙 K) s where
  grade := hc.trans (Category.id_comp _).symm
  left b x hx := by rw [Category.comp_id] at hx; rw [hx, Category.assoc, hl]
  right b y hy := by rw [Category.comp_id] at hy; rw [hy, Category.assoc, hr]

/-- Prescribed maps from the actual endpoint pullbacks extend uniquely over `Δ[1]` to the join. -/
public theorem existsUnique_joinMap (p : K ⟶ Δ[1])
    (f : pullback p (stdSimplex.δ (1 : Fin 2)) ⟶ X) (g : pullback p (stdSimplex.δ (0 : Fin 2)) ⟶ Y) :
    ∃! s : K ⟶ simplicialJoin X Y, s ≫ simplicialJoinColor X Y = p ∧
      pullback.fst p (stdSimplex.δ (1 : Fin 2)) ≫ s = f ≫ simplicialJoinInl X Y ∧
      pullback.fst p (stdSimplex.δ (0 : Fin 2)) ≫ s = g ≫ simplicialJoinInr X Y := by
  refine ⟨extend p f g, ⟨extend_color p f g, extend_inl p f g, extend_inr p f g⟩, ?_⟩
  rintro s ⟨hc, hl, hr⟩
  exact (labelsId p f g hc hl hr).unique (labelsId p f g (extend_color p f g) (extend_inl p f g) (extend_inr p f g))

/-- Maps into a join over the interval agree if they agree on any *presentations* of
both endpoint fibers. In particular the inclusions of a comparison's two summands
suffice when they have been identified as pullback squares in the source. -/
public theorem hom_ext_of_endpointPullbacks {L R : SSet.{u}} (p : K ⟶ Δ[1])
    (l : L ⟶ K) (r : R ⟶ K)
    (hl : IsPullback l (stdSimplex.isTerminalObj₀.from L) p (stdSimplex.δ (1 : Fin 2)))
    (hr : IsPullback r (stdSimplex.isTerminalObj₀.from R) p (stdSimplex.δ (0 : Fin 2)))
    {s t : K ⟶ simplicialJoin X Y}
    (hs : s ≫ simplicialJoinColor X Y = p) (ht : t ≫ simplicialJoinColor X Y = p)
    (left : l ≫ s = l ≫ t) (right : r ≫ s = r ≫ t) : s = t := by
  apply color_ext _ _ (hs.trans ht.symm)
  intro n a i hi
  change a ≫ (t ≫ simplicialJoinColor X Y) = _ at hi
  rw [ht] at hi
  fin_cases i
  · let z := hl.lift a (stdSimplex.isTerminalObj₀.from _) (hi.trans (comp_zero _).symm)
    have hz : z ≫ l = a := hl.lift_fst _ _ _
    rw [← hz, Category.assoc, left, Category.assoc]
  · let z := hr.lift a (stdSimplex.isTerminalObj₀.from _) (hi.trans (comp_one _).symm)
    have hz : z ≫ r = a := hr.lift_fst _ _ _
    rw [← hz, Category.assoc, right, Category.assoc]

/-- Send an interval object to its source and target fibers, in that order. -/
@[expose] public def fibers : Over (Δ[1] : SSet.{u}) ⥤ SSet.{u} × SSet.{u} :=
  (Over.pullback (stdSimplex.δ.{u} (1 : Fin 2)) ⋙ Over.forget _).prod'
    (Over.pullback (stdSimplex.δ.{u} (0 : Fin 2)) ⋙ Over.forget _)

/-- The ordered join, retaining its interval projection. -/
@[expose] public def joinOver : SSet.{u} × SSet.{u} ⥤ Over (Δ[1] : SSet.{u}) where
  obj D := Over.mk (simplicialJoinColor D.1 D.2)
  map h := Over.homMk (simplicialJoinBifunctor.map h) (simplicialJoinColor_naturality h.1 h.2)
  map_id D := by apply Over.OverMorphism.ext; exact simplicialJoinBifunctor.map_id D
  map_comp h k := by apply Over.OverMorphism.ext; exact simplicialJoinBifunctor.map_comp h k

private def fromLeft {D : SSet.{u} × SSet.{u}} {A : Over (Δ[1] : SSet.{u})} (h : A ⟶ joinOver.obj D) :
    pullback A.hom zero ⟶ D.1 :=
  (isPullback_simplicialJoinInl_color D.1 D.2).lift (p₀ A.hom ≫ h.left) (pullback.snd _ _) (by
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (show h.left ≫ simplicialJoinColor _ _ = A.hom from h.w)).trans pullback.condition))

private def fromRight {D : SSet.{u} × SSet.{u}} {A : Over (Δ[1] : SSet.{u})} (h : A ⟶ joinOver.obj D) :
    pullback A.hom one ⟶ D.2 :=
  (isPullback_simplicialJoinInr_color D.1 D.2).lift (p₁ A.hom ≫ h.left) (pullback.snd _ _) (by
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (show h.left ≫ simplicialJoinColor _ _ = A.hom from h.w)).trans pullback.condition))

private theorem fromLeft_fac {D : SSet.{u} × SSet.{u}} {A : Over (Δ[1] : SSet.{u})} (h : A ⟶ joinOver.obj D) :
    fromLeft h ≫ simplicialJoinInl _ _ = p₀ A.hom ≫ h.left := (isPullback_simplicialJoinInl_color _ _).lift_fst _ _ _

private theorem fromRight_fac {D : SSet.{u} × SSet.{u}} {A : Over (Δ[1] : SSet.{u})} (h : A ⟶ joinOver.obj D) :
    fromRight h ≫ simplicialJoinInr _ _ = p₁ A.hom ≫ h.left := (isPullback_simplicialJoinInr_color _ _).lift_fst _ _ _

private def pairing (A : Over (Δ[1] : SSet.{u})) (D : SSet.{u} × SSet.{u}) :
    (fibers.obj A ⟶ D) ≃ (A ⟶ joinOver.obj D) where
  toFun q := Over.homMk (extend A.hom q.1 q.2) (extend_color _ _ _)
  invFun h := fromLeft h ×ₘ fromRight h
  left_inv q := by
    apply Prod.ext
    · let := mono_inl D.1 D.2
      apply (cancel_mono (simplicialJoinInl D.1 D.2)).1
      exact (fromLeft_fac _).trans (extend_inl A.hom q.1 q.2)
    · let := mono_inr D.1 D.2
      apply (cancel_mono (simplicialJoinInr D.1 D.2)).1
      exact (fromRight_fac _).trans (extend_inr A.hom q.1 q.2)
  right_inv h := by
    apply Over.OverMorphism.ext
    exact ((existsUnique_joinMap A.hom (fromLeft h) (fromRight h)).unique
      ⟨extend_color _ _ _, extend_inl _ _ _, extend_inr _ _ _⟩
      ⟨h.w, (fromLeft_fac h).symm, (fromRight_fac h).symm⟩)

@[reassoc] private theorem fiberMap_fst {A B : Over (Δ[1] : SSet.{u})} (k : A ⟶ B) (e : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
    ((Over.pullback e).map k).left ≫ pullback.fst B.hom e = pullback.fst A.hom e ≫ k.left :=
  pullback.lift_fst _ _ _

private theorem pairing_pre {A B : Over (Δ[1] : SSet.{u})} {D : SSet.{u} × SSet.{u}}
    (k : A ⟶ B) (h : B ⟶ joinOver.obj D) :
    (pairing A D).symm (k ≫ h) = fibers.map k ≫ (pairing B D).symm h := by
  apply Prod.ext
  · let := mono_inl D.1 D.2
    apply (cancel_mono (simplicialJoinInl D.1 D.2)).1
    change fromLeft (k ≫ h) ≫ _ = (((Over.pullback zero.{u}).map k).left ≫ fromLeft h) ≫ _
    rw [fromLeft_fac, Category.assoc, fromLeft_fac]
    exact (fiberMap_fst_assoc k zero h.left).symm
  · let := mono_inr D.1 D.2
    apply (cancel_mono (simplicialJoinInr D.1 D.2)).1
    change fromRight (k ≫ h) ≫ _ = (((Over.pullback one.{u}).map k).left ≫ fromRight h) ≫ _
    rw [fromRight_fac, Category.assoc, fromRight_fac]
    exact (fiberMap_fst_assoc k one h.left).symm

private theorem pairing_post {A : Over (Δ[1] : SSet.{u})} {D E : SSet.{u} × SSet.{u}}
    (q : fibers.obj A ⟶ D) (k : D ⟶ E) :
    pairing A E (q ≫ k) = pairing A D q ≫ joinOver.map k := by
  apply Over.OverMorphism.ext
  apply (existsUnique_joinMap A.hom (q.1 ≫ k.1) (q.2 ≫ k.2)).unique
  · exact ⟨extend_color _ _ _, extend_inl _ _ _, extend_inr _ _ _⟩
  refine ⟨(pairing A D q ≫ joinOver.map k).w, ?_, ?_⟩
  · let l : pullback A.hom zero ⟶ D.1 := q.1
    let r : pullback A.hom one ⟶ D.2 := q.2
    change p₀ A.hom ≫ extend A.hom l r ≫ simplicialJoinBifunctor.map k = (l ≫ k.1) ≫ _
    rw [← Category.assoc, extend_inl A.hom l r, Category.assoc, Category.assoc]
    exact congrArg (l ≫ ·) (simplicialJoinInl_naturality k.1 k.2)
  · let l : pullback A.hom zero ⟶ D.1 := q.1
    let r : pullback A.hom one ⟶ D.2 := q.2
    change p₁ A.hom ≫ extend A.hom l r ≫ simplicialJoinBifunctor.map k = (r ≫ k.2) ≫ _
    rw [← Category.assoc, extend_inr A.hom l r, Category.assoc, Category.assoc]
    exact congrArg (r ≫ ·) (simplicialJoinInr_naturality k.1 k.2)

private def pairingCore : Adjunction.CoreHomEquiv fibers.{u} joinOver where
  homEquiv := pairing
  homEquiv_naturality_left_symm := pairing_pre
  homEquiv_naturality_right := pairing_post

/-- The ordered join over the interval is right adjoint to taking the two strict endpoint fibers. -/
public def adjunction : fibers.{u} ⊣ joinOver := Adjunction.mkOfHomEquiv pairingCore

/-- On the fiber at 0 the extension is the prescribed left map followed by the join inclusion. -/
@[reassoc] public theorem adjunction_homEquiv_inl (A : Over (Δ[1] : SSet.{u})) (D : SSet.{u} × SSet.{u})
    (q : fibers.obj A ⟶ D) :
    pullback.fst A.hom (stdSimplex.δ (1 : Fin 2)) ≫ ((adjunction.homEquiv A D) q).left =
      q.1 ≫ simplicialJoinInl D.1 D.2 := by
  rw [adjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact extend_inl A.hom q.1 q.2

/-- On the fiber at 1 the extension is the prescribed right map followed by the join inclusion. -/
@[reassoc] public theorem adjunction_homEquiv_inr (A : Over (Δ[1] : SSet.{u})) (D : SSet.{u} × SSet.{u})
    (q : fibers.obj A ⟶ D) :
    pullback.fst A.hom (stdSimplex.δ (0 : Fin 2)) ≫ ((adjunction.homEquiv A D) q).left =
      q.2 ≫ simplicialJoinInr D.1 D.2 := by
  rw [adjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact extend_inr A.hom q.1 q.2

end
end LeanFormalizations.Quasicategories.JoinEndpoint
