module

public import LeanFormalizations.Quasicategories.KanSquareReplacement

/-!
# One leg, both legs, or a moving Kan cospan

The same canonical one-leg gap compares with any supplied fibrational test cospan. Lift
once from the anodyne entrance and compare pullbacks of Kan fibrations. Taking the test
cospan to be the two functorial replacements, or a single arbitrary replacement over the
old base, identifies the two tests without requiring that arbitrary choices be functorial.
-/

@[expose] public section
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen
universe u
namespace LeanFormalizations.Quasicategories.KanSquare
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {P A B S : SSet.{u}} {x : P ⟶ A} {y : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}

/-- A pullback with fibrational first leg and Kan test object is Kan. -/
theorem kanPull (f : A ⟶ S) (g : B ⟶ S) [Fibration f] [B.KanComplex] : (pullback f g).KanComplex := by
  let _ := kanFibration_pullback_snd f g
  exact isFibrant_of_fibration (pullback.snd f g)

/-- On arbitrary corners the existential definition still retains the actual square.
Do not infer replacement invariance here without fibrancy. -/
theorem iff_exists (sq : CommSq x y f g) : IsHomotopyCartesian x y f g ↔ ∃ r : Replacement f, HE (single sq r) :=
  ⟨fun h ↦ h.exists_gap, fun h ↦ ⟨sq,h⟩⟩

/-- A strict pullback along an already fibrational leg passes the raw test, regardless
of the corners: use that very leg and the canonical isomorphism into its pullback. -/
theorem of_isPullback [Fibration f] (s : IsPullback x y f g) : IsHomotopyCartesian x y f g := by
  refine ⟨s.toCommSq, self f, ?_⟩
  have e : single s.toCommSq (self f) = s.isoPullback.hom := by
    apply pullback.hom_ext <;> simp [single,self]
  exact e.symm ▸ he_iso _

/-- Resolve the first leg only. -/
def oneGap (sq : CommSq x y f g) : P ⟶ pullback (factor f).p g :=
  pullback.lift (x ≫ (factor f).i) y (by rw [Category.assoc,(factor f).fac,sq.w])

variable {A' B' S' : SSet.{u}} {f' : A' ⟶ S'} {g' : B' ⟶ S'} (sq : CommSq x y f g)
    (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S') (ha : f ≫ z = a ≫ f') (hb : g ≫ z = b ≫ g')

/-- Gap of the original apex to a second cospan. -/
def testGap : P ⟶ pullback f' g' := pullback.lift (x ≫ a) (y ≫ b) (by
  rw [Category.assoc,Category.assoc,← ha,← hb,← Category.assoc,sq.w,Category.assoc])

include ha in
private theorem compareSquare : CommSq a (factor f).i f' ((factor f).p ≫ z) :=
  ⟨ha.symm.trans ((factor f).fac_assoc z).symm⟩

variable [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    [A'.KanComplex] [B'.KanComplex] [S'.KanComplex]

omit [P.KanComplex] in
/-- Extend the original leg map across the chosen anodyne entrance. Both this extension
and the induced pullback comparison are equivalences. The latter preserves the original
gap and both projection equations, even if the test fibration was chosen independently. -/
theorem exists_testComparison [Fibration f'] (ea : HE a) (eb : HE b) (ez : HE z) :
    ∃ (l : (factor f).Z ⟶ A') (k : pullback (factor f).p g ⟶ pullback f' g'),
      (factor f).i ≫ l = a ∧ l ≫ f' = (factor f).p ≫ z ∧ HE l ∧ HE k ∧
      k ≫ pullback.fst f' g' = pullback.fst (factor f).p g ≫ l ∧
      k ≫ pullback.snd f' g' = pullback.snd (factor f).p g ≫ b ∧
      oneGap sq ≫ k = testGap sq a b z ha hb := by
  let s := compareSquare a z ha
  let _ : HasLiftingProperty (factor f).i f' := (factor f).hi f' ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance)
  have el : HE s.lift := (cancel_left _ _ (factor_he f)).1 (s.fac_left.symm ▸ ea)
  let t := pullback.map (factor f).p g f' g' s.lift b z s.fac_right.symm hb
  have et : HE t := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans b s.lift z hb.symm s.fac_right eb el ez
  have eq : oneGap sq ≫ t = testGap sq a b z ha hb := by
    apply pullback.hom_ext
    · simp only [t,oneGap,testGap,Category.assoc,pullback.lift_fst,pullback.lift_fst_assoc,s.fac_left]
    · simp only [t,oneGap,testGap,Category.assoc,pullback.lift_snd,pullback.lift_snd_assoc]
  exact ⟨s.lift,t,s.fac_left,s.fac_right,el,et,pullback.lift_fst ..,pullback.lift_snd ..,eq⟩

/-- An arbitrary equivalent fibrational test cospan computes the same gap condition. -/
theorem oneGap_iff_test [Fibration f'] (ea : HE a) (eb : HE b) (ez : HE z) :
    HE (oneGap sq) ↔ HE (testGap sq a b z ha hb) := by
  obtain ⟨_,k,_,_,_,ek,_,_,eq⟩ := exists_testComparison sq a b z ha hb ea eb ez
  let _ := kanPull (factor f).p g
  let _ := kanPull f' g'
  exact (cancel_right _ _ ek).symm.trans (iff_of_eq (congrArg (fun m ↦ HE m) eq))

/-- The two functorial replacements and the one functorial replacement give the same answer. -/
theorem oneGap_iff_gap : HE (oneGap sq) ↔ HE (gap sq) :=
  oneGap_iff_test sq (factor f).i (factor g).i (𝟙 S) (by simp) (by simp) (factor_he f) (factor_he g) (he_iso _)

/-- Comparison with *any* first-leg replacement. Its entrance need not be anodyne. -/
theorem gap_iff_single (r : Replacement f) : HE (gap sq) ↔ HE (single sq r) := by
  let _ : Fibration r.p := (fibration_iff _).2 r.hp
  let _ : r.Z.KanComplex := isFibrant_of_fibration r.p
  have h := oneGap_iff_test (f' := r.p) (g' := g) sq r.i (𝟙 B) (𝟙 S) (by simp) (by simp) r.hi (he_iso _) (he_iso _)
  have eq : testGap (f' := r.p) (g' := g) sq r.i (𝟙 B) (𝟙 S) (by simp) (by simp) = single sq r := by
    apply pullback.hom_ext <;> simp [testGap,single]
  exact (oneGap_iff_gap sq).symm.trans (h.trans (iff_of_eq (congrArg (fun k ↦ HE k) eq)))

/-- The raw existential criterion agrees on Kan corners with the functorial two-sided gap. -/
theorem iff_gap : IsHomotopyCartesian x y f g ↔ HE (gap sq) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨sq,chosen f,(gap_iff_single sq (chosen f)).1 h⟩⟩
  obtain ⟨r,hr⟩ := h.exists_gap
  exact (gap_iff_single sq r).2 hr

theorem iff_forall : IsHomotopyCartesian x y f g ↔ ∀ r : Replacement f, HE (single sq r) :=
  ⟨fun h r ↦ (gap_iff_single sq r).1 ((iff_gap sq).1 h), fun h ↦ ⟨sq,chosen f,h (chosen f)⟩⟩

/-- Test on any equivalent Kan cospan with a fibrational first leg. -/
theorem iff_test [Fibration f'] (ea : HE a) (eb : HE b) (ez : HE z) :
    IsHomotopyCartesian x y f g ↔ HE (testGap sq a b z ha hb) :=
  (iff_gap sq).trans ((oneGap_iff_gap sq).symm.trans (oneGap_iff_test sq a b z ha hb ea eb ez))

/-- Test both independently chosen factorizations with the old apex and both old legs.
Only their terminal legs are required to be fibrations. -/
theorem iff_double (R : Replacement f) (T : Replacement g) : IsHomotopyCartesian x y f g ↔
    HE (pullback.lift (f := R.p) (g := T.p) (x ≫ R.i) (y ≫ T.i) (by rw [Category.assoc, Category.assoc, R.fac, T.fac, sq.w])) := by
  let _ : Fibration R.p := (fibration_iff _).2 R.hp
  let _ : Fibration T.p := (fibration_iff _).2 T.hp
  let _ : R.Z.KanComplex := isFibrant_of_fibration R.p
  let _ : T.Z.KanComplex := isFibrant_of_fibration T.p
  exact iff_test (f' := R.p) (g' := T.p) sq R.i T.i (𝟙 S)
    (by rw [Category.comp_id,R.fac]) (by rw [Category.comp_id,T.fac]) R.hi T.hi (he_iso _)

/-- If the original leg is a Kan fibration, no modification of its gap is needed. -/
theorem iff_fibration [Fibration f] : IsHomotopyCartesian x y f g ↔ HE (pullback.lift x y sq.w) := by
  have eq : single sq (self f) = pullback.lift x y sq.w := by
    apply pullback.hom_ext <;> simp [single,self]
  exact (iff_gap sq).trans ((gap_iff_single sq (self f)).trans (iff_of_eq (congrArg (fun k ↦ HE k) eq)))

include sq in
/-- Flipping the square compares the two-sided gaps via the actual pullback symmetry. -/
theorem flip_iff : IsHomotopyCartesian x y f g ↔ IsHomotopyCartesian y x g f := by
  let e := pullbackSymmetry (factor f).p (factor g).p
  have eq : gap sq ≫ e.hom = gap sq.flip := by apply pullback.hom_ext <;> simp [e]
  exact (iff_gap sq).trans ((cancel_right _ _ (he_iso e.hom)).symm.trans
    ((iff_of_eq (congrArg (fun k ↦ HE k) eq)).trans (iff_gap sq.flip).symm))

end
end LeanFormalizations.Quasicategories.KanSquare
