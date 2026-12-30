module

public import LeanFormalizations.Quasicategories.LeftHornRelativeOvercategoryLifting
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# Joined and relative overcategory lifting squares

Cisinski Lemma 3.4.20 transposes a lifting square for the joined pushout into
the relative overcategory over the right-hand diagram determined by its upper
map. The correspondence sends each filler to its adjoint and recovers the
original filler from the underlying map of the inverse adjoint.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

/-- The ambient lifting property is equivalent to the relative lifting property
for every choice of the diagram on the right. -/
theorem hasLiftingProperty_join_iff_leftJoinExtensionsRelativeComparison
    {A B K L X Y : SSet.{u}} (i : A ⟶ B) (j : K ⟶ L) (q : X ⟶ Y)
    (P : (Functor.curry.obj simplicialJoinBifunctor).PushoutObjObj i j) :
    HasLiftingProperty P.ι q ↔
      ∀ d : L ⟶ X, HasLiftingProperty i (leftJoinExtensionsRelativeComparison j d q) := by
  constructor
  · intro h d
    exact hasLiftingProperty_leftJoinExtensionsRelativeComparison_of_isPushout i j d q
      P.isPushout.flip P.inr_ι P.inl_ι h
  · exact hasLiftingProperty_of_leftJoinExtensionsRelativeComparison i j q
      P.isPushout.flip P.inr_ι P.inl_ι

/-- The adjoint square and the equivalence on the actual fillers of a joined
lifting square. The first projection of the lower adjoint map comes from
`B ⋆ K`, and the second comes from the given lower map on `B ⋆ L`. -/
@[expose]
noncomputable def leftJoinExtensionsRelativeLiftEquiv
    {A B K L X Y : SSet.{u}} (i : A ⟶ B) (j : K ⟶ L) (q : X ⟶ Y)
    (P : (Functor.curry.obj simplicialJoinBifunctor).PushoutObjObj i j)
    {a : P.pt ⟶ X} {b : simplicialJoin B L ⟶ Y} (sq : CommSq a P.ι q b) :
    Σ φ : Arrow.mk i ⟶
      Arrow.mk (leftJoinExtensionsRelativeComparison j (simplicialJoinInr A L ≫ P.inr ≫ a) q),
      sq.LiftStruct ≃ Arrow.LiftStruct φ := by
  let aL : simplicialJoin A L ⟶ X := P.inr ≫ a
  let aK : simplicialJoin B K ⟶ X := P.inl ≫ a
  have hιL : P.inr ≫ P.ι = simplicialJoinBifunctor.map (i ×ₘ 𝟙 L) := P.inr_ι
  have hιK : P.inl ≫ P.ι = simplicialJoinBifunctor.map (𝟙 B ×ₘ j) := P.inl_ι
  have hagree : simplicialJoinBifunctor.map (𝟙 A ×ₘ j) ≫ aL =
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 K) ≫ aK := by
    have hw : simplicialJoinBifunctor.map (i ×ₘ 𝟙 K) ≫ P.inl =
        simplicialJoinBifunctor.map (𝟙 A ×ₘ j) ≫ P.inr := P.isPushout.w
    simpa only [aL, aK, Category.assoc] using congrArg (fun f ↦ f ≫ a) hw.symm
  have haL : simplicialJoinBifunctor.map (i ×ₘ 𝟙 L) ≫ b = aL ≫ q := by
    rw [← hιL, Category.assoc, ← sq.w, ← Category.assoc]
  have haK : simplicialJoinBifunctor.map (𝟙 B ×ₘ j) ≫ b = aK ≫ q := by
    rw [← hιK, Category.assoc, ← sq.w, ← Category.assoc]
  let d := simplicialJoinInr A L ≫ aL
  have hdK : simplicialJoinInr B K ≫ aK = j ≫ d := by
    calc
      _ = simplicialJoinInr A K ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 K) ≫ aK := by
        rw [← Category.assoc (simplicialJoinInr A K), simplicialJoinInr_naturality, Category.id_comp]
      _ = simplicialJoinInr A K ≫ simplicialJoinBifunctor.map (𝟙 A ×ₘ j) ≫ aL := by rw [hagree]
      _ = _ := by
        rw [← Category.assoc (simplicialJoinInr A K), simplicialJoinInr_naturality, Category.assoc]
  have hdY : simplicialJoinInr B L ≫ b = d ≫ q := by
    calc
      _ = simplicialJoinInr A L ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 L) ≫ b := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
      _ = _ := by rw [haL, ← Category.assoc]
  let adjL := simplicialJoinUnderRightAdjunction L
  let adjK := simplicialJoinUnderRightAdjunction K
  let af : (simplicialJoinUnderRight L).obj A ⟶ Under.mk d := Under.homMk aL rfl
  let bf : (simplicialJoinUnderRight K).obj B ⟶ Under.mk (j ≫ d) := Under.homMk aK hdK
  let cf : (simplicialJoinUnderRight L).obj B ⟶ Under.mk (d ≫ q) := Under.homMk b hdY
  let f : A ⟶ leftJoinExtensions d := adjL.homEquiv A (Under.mk d) af
  let gK : B ⟶ leftJoinExtensions (j ≫ d) := adjK.homEquiv B (Under.mk (j ≫ d)) bf
  let gY : B ⟶ leftJoinExtensions (d ≫ q) := adjL.homEquiv B (Under.mk (d ≫ q)) cf
  have condition : gK ≫ leftJoinExtensionsPostcomp (j ≫ d) q ≫
      (leftJoinExtensionsAssocIso j d q).hom = gY ≫ leftJoinExtensionsRestrict j (d ≫ q) := by
    rw [← Category.assoc gK]
    let bfq := bf ≫ Under.homMk (V := Under.mk ((j ≫ d) ≫ q)) q rfl
    have h : (Under.homMk bfq.right ((Under.w bfq).trans (Category.assoc j d q)) :
        (simplicialJoinUnderRight K).obj B ⟶ Under.mk (j ≫ d ≫ q)) =
      restrictJoinUnderRight j (d ≫ q) cf := Under.UnderMorphism.ext haK.symm
    exact (congrArg (fun u : B ⟶ leftJoinExtensions ((j ≫ d) ≫ q) ↦
        u ≫ (leftJoinExtensionsAssocIso j d q).hom)
      (leftJoinExtensionsPostcomp_homEquiv (j ≫ d) q bf)).trans
      ((leftJoinExtensionsAssocIso_homEquiv j d q bfq).trans
        ((congrArg (adjK.homEquiv B (Under.mk (j ≫ d ≫ q))) h).trans
          (leftJoinExtensionsRestrict_homEquiv j (d ≫ q) cf).symm))
  let g := pullback.lift gK gY condition
  have hgK : g ≫ pullback.fst _ _ = gK := pullback.lift_fst _ _ _
  have hgY : g ≫ pullback.snd _ _ = gY := pullback.lift_snd _ _ _
  let r := leftJoinExtensionsRelativeComparison j d q
  have hw : f ≫ r = i ≫ g := by
    apply pullback.hom_ext
    · rw [Category.assoc f, leftJoinExtensionsRelativeComparison_fst, Category.assoc i, hgK]
      exact (leftJoinExtensionsRestrict_homEquiv j d af).trans
        ((congrArg (adjK.homEquiv A (Under.mk (j ≫ d)))
          (Under.UnderMorphism.ext hagree)).trans (adjK.homEquiv_naturality_left i bf))
    · rw [Category.assoc f, leftJoinExtensionsRelativeComparison_snd, Category.assoc i, hgY]
      exact (leftJoinExtensionsPostcomp_homEquiv d q af).trans
        ((congrArg (adjL.homEquiv A (Under.mk (d ≫ q)))
          (Under.UnderMorphism.ext haL.symm)).trans (adjL.homEquiv_naturality_left i cf))
  let φ : Arrow.mk i ⟶ Arrow.mk r := Arrow.homMk f g hw
  have onL (l : sq.LiftStruct) : simplicialJoinBifunctor.map (i ×ₘ 𝟙 L) ≫ l.l = aL := by
    rw [← hιL, Category.assoc, l.fac_left]
  have onK (l : sq.LiftStruct) : simplicialJoinBifunctor.map (𝟙 B ×ₘ j) ≫ l.l = aK := by
    rw [← hιK, Category.assoc, l.fac_left]
  let underLift (l : sq.LiftStruct) : (simplicialJoinUnderRight L).obj B ⟶ Under.mk d := by
    let ell : simplicialJoin B L ⟶ X := l.l
    have h : simplicialJoinInr B L ≫ ell = d := by
      have hn := simplicialJoinInr_naturality i (𝟙 L)
      rw [Category.id_comp] at hn
      change _ = simplicialJoinInr A L ≫ aL
      rw [← hn, Category.assoc,
        show simplicialJoinBifunctor.map (i ×ₘ 𝟙 L) ≫ ell = aL from onL l]
    exact Under.homMk ell h
  let toRelative (l : sq.LiftStruct) : Arrow.LiftStruct φ := by
    let u := underLift l
    let m : B ⟶ leftJoinExtensions d := adjL.homEquiv B (Under.mk d) u
    have hmL : (simplicialJoinUnderRight L).map i ≫ u = af :=
      Under.UnderMorphism.ext (onL l)
    have hmK : restrictJoinUnderRight j d u = bf := Under.UnderMorphism.ext (onK l)
    have hmY : u ≫ Under.homMk (V := Under.mk (d ≫ q)) q rfl = cf :=
      Under.UnderMorphism.ext l.fac_right
    refine ⟨m, ?_, ?_⟩
    · exact (adjL.homEquiv_naturality_left i u).symm.trans
        (congrArg (adjL.homEquiv A (Under.mk d)) hmL)
    · change m ≫ r = g
      apply pullback.hom_ext
      · rw [Category.assoc m, leftJoinExtensionsRelativeComparison_fst, hgK]
        exact (leftJoinExtensionsRestrict_homEquiv j d u).trans
          (congrArg (adjK.homEquiv B (Under.mk (j ≫ d))) hmK)
      · rw [Category.assoc m, leftJoinExtensionsRelativeComparison_snd, hgY]
        exact (leftJoinExtensionsPostcomp_homEquiv d q u).trans
          (congrArg (adjL.homEquiv B (Under.mk (d ≫ q))) hmY)
  let toAmbient (m : Arrow.LiftStruct φ) : sq.LiftStruct := by
    let v : B ⟶ leftJoinExtensions d := m.l
    let u := (adjL.homEquiv B (Under.mk d)).symm v
    have hu : adjL.homEquiv B (Under.mk d) u = v :=
      (adjL.homEquiv B (Under.mk d)).apply_symm_apply _
    have hm : v ≫ r = g := m.fac_right
    have huL : (simplicialJoinUnderRight L).map i ≫ u = af := by
      apply (adjL.homEquiv A (Under.mk d)).injective
      rw [adjL.homEquiv_naturality_left, hu]
      exact m.fac_left
    have huK : restrictJoinUnderRight j d u = bf := by
      apply (adjK.homEquiv B (Under.mk (j ≫ d))).injective
      rw [← leftJoinExtensionsRestrict_homEquiv, hu]
      change v ≫ leftJoinExtensionsRestrict j d = gK
      rw [← leftJoinExtensionsRelativeComparison_fst j d q]
      change v ≫ r ≫ pullback.fst _ _ = gK
      rw [← Category.assoc v, hm]
      exact hgK
    have huY : u ≫ Under.homMk (V := Under.mk (d ≫ q)) q rfl = cf := by
      apply (adjL.homEquiv B (Under.mk (d ≫ q))).injective
      rw [← leftJoinExtensionsPostcomp_homEquiv, hu]
      change v ≫ leftJoinExtensionsPostcomp d q = gY
      rw [← leftJoinExtensionsRelativeComparison_snd j d q]
      change v ≫ r ≫ pullback.snd _ _ = gY
      rw [← Category.assoc v, hm]
      exact hgY
    let ell : simplicialJoin B L ⟶ X := u.right
    refine ⟨ell, ?_, congrArg Under.Hom.right huY⟩
    apply P.isPushout.hom_ext
    · rw [← Category.assoc P.inl, hιK]
      exact congrArg Under.Hom.right huK
    · rw [← Category.assoc P.inr, hιL]
      exact congrArg Under.Hom.right huL
  refine ⟨φ, ⟨toRelative, toAmbient, ?_, ?_⟩⟩
  · intro l
    apply CommSq.LiftStruct.ext
    change ((adjL.homEquiv B (Under.mk d)).symm
      ((adjL.homEquiv B (Under.mk d)) (underLift l))).right = l.l
    simp only [Equiv.symm_apply_apply]
    rfl
  · intro m
    apply CommSq.LiftStruct.ext
    let u := (adjL.homEquiv B (Under.mk d)).symm m.l
    have hu : underLift (toAmbient m) = u := Under.UnderMorphism.ext rfl
    change (adjL.homEquiv B (Under.mk d)) (underLift (toAmbient m)) = m.l
    exact (congrArg (adjL.homEquiv B (Under.mk d)) hu).trans
      ((adjL.homEquiv B (Under.mk d)).apply_symm_apply _)

end LeanFormalizations.Quasicategories
