module

public import LeanFormalizations.Quasicategories.RightAnodyneSaturation
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.IsDiscrete
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Recognition of the contravariant model on an arbitrary slice

[Cisinski 4.1.5, pp. 138–140](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=154),
30 July 2026. Use the existing component localization and the lifting argument of
[2.4.23, 29–31, pp. 57–62](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=73).
The missing factorization is isolated explicitly. For the small-generation
step of 2.4.39 it suffices to bound solutions to boundary squares. No model on the slice is assumed
in the lifting or saturation arguments.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u

namespace LeanFormalizations.Quasicategories.RightFibrationCategory.Contravariant

variable (S : SSet.{u})

/-- The maps inverted by the component localization after right replacement. -/
abbrev equivalences : MorphismProperty (Over S) :=
  (isomorphisms _).inverseImage (sliceComponents S)

/-- The proposed trivial cofibrations on the whole slice. -/
abbrev trivialCofs : MorphismProperty (Over S) :=
  monomorphisms _ ⊓ equivalences S

/-- The right fibrations whose target is itself right fibrant over the base. -/
abbrev tests : MorphismProperty (Over S) :=
  fun _ Y p ↦ rightFibrations p.left ∧ rightFibrations Y.hom

/-- The two underlying factorization systems pass to actual triangles. -/
private theorem over_wfs (I : MorphismProperty SSet.{u}) [I.HasFactorization I.rlp]
    [I.IsStableUnderRetracts] :
    IsWeakFactorizationSystem (I.over (X := S)) I.rlp.over := by
  have ret (P : MorphismProperty SSet.{u}) [P.IsStableUnderRetracts] :
      (P.over (X := S)).IsStableUnderRetracts := by
    rw [over_eq_inverseImage]
    infer_instance
  have := ret I
  have := ret I.rlp
  apply IsWeakFactorizationSystem.mk'
  intro A B X Y i p hi hp
  have : HasLiftingProperty i.left p.left := (show I.rlp p.left from hp) _ hi
  exact HasLiftingProperty.over i p

private theorem anodyne_wfs :
    IsWeakFactorizationSystem (sliceRightAnodyne S) rightFibrations.over := by
  have e : rightAnodyneExtensions.{u}.rlp = rightFibrations := hornFibrations_eq_rlp.2.symm
  have : HasFactorization rightAnodyneExtensions.{u} rightAnodyneExtensions.rlp := by
    rw [e]
    infer_instance
  have : rightAnodyneExtensions.{u}.IsStableUnderRetracts :=
    rightFibrations.llp_isStableUnderRetracts
  have h := over_wfs S rightAnodyneExtensions
  rw [e] at h
  exact h

private theorem mono_wfs :
    IsWeakFactorizationSystem (monomorphisms (Over S)) (monomorphisms SSet.{u}).rlp.over := by
  have e : monomorphisms (Over S) = (monomorphisms SSet).over := by
    funext X Y i
    exact propext (show Mono i ↔ Mono i.left from
      ⟨fun _ ↦ inferInstance, fun _ ↦ Over.mono_of_mono_left i⟩)
  rw [e]
  exact over_wfs S _

variable {S} {X Y : Over S}

private theorem anodyne_mono (i : X ⟶ Y) (hi : sliceRightAnodyne S i) : Mono i := by
  have : Mono i.left := ((anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map _).1
    (rightAnodyneExtensions_le_anodyneExtensions i.left hi)).1
  exact Over.mono_of_mono_left i

private theorem anodyne_le : sliceRightAnodyne S ≤ trivialCofs S :=
  fun _ _ i hi ↦ ⟨anodyne_mono i hi, isIso_sliceComponents_map_of_rightAnodyne i hi⟩

private theorem anodyne_lifts : sliceRightAnodyne S ≤ (tests S).llp := by
  intro A B i hi U V p hp
  have := anodyne_wfs S
  exact hasLiftingProperty_of_wfs i p hi (show rightFibrations.over p from hp.1)

/-- Over a right-fibrant target the proposed trivial cofibrations coincide
with the right-anodyne maps. No condition on the source is needed. -/
theorem trivialCof_iff_anodyne (i : X ⟶ Y) (hY : rightFibrations Y.hom) :
    trivialCofs S i ↔ rightAnodyneExtensions i.left := by
  refine ⟨fun hi ↦ ?_, fun hi ↦ anodyne_le i hi⟩
  have : Mono i := hi.1
  exact (rightAnodyne_iff_isRightCofinal i.left).2
    ((isIso_sliceComponents_map_iff_isRightCofinal i hY).1 hi.2)

private theorem anodyne_of_lifts (i : X ⟶ Y) (hY : rightFibrations Y.hom)
    (hi : (tests S).llp i) : sliceRightAnodyne S i := by
  have := anodyne_wfs S
  let d := factorizationData (sliceRightAnodyne S) rightFibrations.over i
  have : HasLiftingProperty i d.p := hi _ ⟨d.hp, hY⟩
  rw [← llp_eq_of_wfs (sliceRightAnodyne S) rightFibrations.over]
  exact of_retract (RetractArrow.ofLeftLiftingProperty d.fac)
    (fun _ _ p hp ↦ hasLiftingProperty_of_wfs d.i p d.hi hp)

/-- The lifting characterization of 2.4.30 for the component localization.
It recovers monicity as well as invertibility. -/
theorem trivialCofs_eq_llp (S : SSet.{u}) : trivialCofs S = (tests S).llp := by
  funext X Y i
  let j : Y ⟶ ((rightReplacement S).obj Y).obj := (rightReplacementUnit S).app Y
  have hj : sliceRightAnodyne S j := rightAnodyne_rightReplacementUnit S Y
  have hR := ((rightReplacement S).obj Y).property
  have : IsIso ((sliceComponents S).map j) := (anodyne_le j hj).2
  have : Mono j := anodyne_mono j hj
  apply propext
  constructor
  · intro hi
    have : Mono i := hi.1
    have : IsIso ((sliceComponents S).map i) := hi.2
    have hc : trivialCofs S (i ≫ j) := by
      refine ⟨show Mono (i ≫ j) by infer_instance, ?_⟩
      change IsIso ((sliceComponents S).map (i ≫ j))
      rw [Functor.map_comp]
      infer_instance
    have h := (trivialCof_iff_anodyne (i ≫ j) hR).1 hc
    intro U V p hp
    have : HasLiftingProperty (i ≫ j) p := anodyne_lifts (i ≫ j) h _ hp
    constructor
    intro a b sq
    have e : CommSq b.left j.left V.hom ((rightReplacement S).obj Y).obj.hom :=
      ⟨b.w.trans j.w.symm⟩
    have : HasLiftingProperty j.left V.hom :=
      (show rightAnodyneExtensions j.left from hj) _ hp.2
    let b' : ((rightReplacement S).obj Y).obj ⟶ V := Over.homMk e.lift e.fac_right
    have hb : j ≫ b' = b := Over.OverMorphism.ext e.fac_left
    have t : CommSq a (i ≫ j) p b' := ⟨by rw [Category.assoc, hb, sq.w]⟩
    exact CommSq.HasLift.mk' ⟨j ≫ t.lift, by rw [← Category.assoc, t.fac_left],
      by rw [Category.assoc, t.fac_right, hb]⟩
  · intro hi
    have h := anodyne_of_lifts (i ≫ j) hR
      ((tests S).llp.comp_mem _ _ hi (anodyne_lifts j hj))
    have : Mono (i ≫ j) := anodyne_mono _ h
    refine ⟨mono_of_mono i j, ?_⟩
    have hw : IsIso ((sliceComponents S).map (i ≫ j)) := (anodyne_le _ h).2
    rw [Functor.map_comp, isIso_comp_right_iff] at hw
    exact hw

/-- The saturation conclusion of 2.4.31 on any simplicial slice. -/
theorem saturated (S : SSet.{u}) : StrictPrefixSaturated.{u} (trivialCofs S) := by
  rw [trivialCofs_eq_llp]
  exact StrictPrefixSaturated.llp.{u} _


/-- Every candidate fibration is a right fibration, even with a nonfibrant target. -/
theorem right_of_rlp (p : X ⟶ Y) (hp : (trivialCofs S).rlp p) : rightFibrations p.left := by
  have := anodyne_wfs S
  have h := antitone_rlp (anodyne_le (S := S)) p hp
  rw [rlp_eq_of_wfs (sliceRightAnodyne S) rightFibrations.over] at h
  exact h

/-- The fibration criterion of 4.1.5 over a right-fibrant target. -/
theorem rlp_iff (p : X ⟶ Y) (hY : rightFibrations Y.hom) :
    (trivialCofs S).rlp p ↔ rightFibrations p.left := by
  refine ⟨right_of_rlp p, fun hp ↦ ?_⟩
  rw [trivialCofs_eq_llp]
  exact fun _ _ _ hi ↦ hi p ⟨hp, hY⟩

/-- The fibrant object test on the actual map to the identity of the base. -/
theorem terminal_iff (X : Over S) :
    (trivialCofs S).rlp (Over.homMk X.hom (Category.comp_id _) : X ⟶ Over.mk (𝟙 S)) ↔
      rightFibrations X.hom :=
  rlp_iff _ (rightFibrations.id_mem S)

/-- With a right-fibrant target the right-anodyne factorization already works. -/
theorem factorization_of_target (f : X ⟶ Y) (hY : rightFibrations Y.hom) :
    Nonempty (MapFactorizationData (trivialCofs S) (trivialCofs S).rlp f) := by
  have := anodyne_wfs S
  let d := factorizationData (sliceRightAnodyne S) rightFibrations.over f
  exact ⟨⟨d.Z, d.i, d.p, d.fac, anodyne_le d.i d.hi, (rlp_iff d.p hY).2 d.hp⟩⟩

/-- The trivial fibration calculation of 2.4.23 on this slice. -/
theorem trivial_fibrations (S : SSet.{u}) :
    (trivialCofs S).rlp ⊓ equivalences S = (monomorphisms SSet.{u}).rlp.over (X := S) := by
  have := mono_wfs S
  refine le_antisymm ?_ ?_
  · intro A B p hp
    let d := factorizationData (monomorphisms (Over S)) (monomorphisms SSet).rlp.over p
    have hw : equivalences S d.p := isIso_sliceComponents_map_of_isRightCofinal d.p
      (isRightCofinal_of_rlp_monomorphisms d.hp)
    have hi : trivialCofs S d.i :=
      ⟨d.hi, (equivalences S).of_postcomp d.i d.p hw (d.fac.symm ▸ hp.2)⟩
    have : HasLiftingProperty d.i p := hp.1 _ hi
    have ret : ((monomorphisms SSet.{u}).rlp.over (X := S)).IsStableUnderRetracts := by
      rw [over_eq_inverseImage]
      infer_instance
    exact of_retract (RetractArrow.ofRightLiftingProperty d.fac) d.hp
  · intro A B p hp
    exact ⟨fun _ _ i hi ↦ hasLiftingProperty_of_wfs i p hi.1 hp,
      isIso_sliceComponents_map_of_isRightCofinal p (isRightCofinal_of_rlp_monomorphisms hp)⟩

/-- The remaining factorization assertion, expressed without any model structure. -/
abbrev Factors (S : SSet.{u}) : Prop := HasFactorization (trivialCofs S) (trivialCofs S).rlp

/-- With that one factorization, the actual model on the entire slice. -/
noncomputable abbrev model (h : Factors S) : ModelCategory (Over S) where
  categoryWithCofibrations := ⟨monomorphisms _⟩
  categoryWithWeakEquivalences := ⟨equivalences S⟩
  categoryWithFibrations := ⟨(trivialCofs S).rlp⟩
  cm2 := (inferInstance : (equivalences S).HasTwoOutOfThreeProperty)
  cm3a := (inferInstance : (equivalences S).IsStableUnderRetracts)
  cm3b := (inferInstance : (trivialCofs S).rlp.IsStableUnderRetracts)
  cm3c := (inferInstance : (monomorphisms (Over S)).IsStableUnderRetracts)
  cm4a i p hi hw hp := (show (trivialCofs S).rlp p from hp.1) i ⟨hi.1, hw.1⟩
  cm4b i p hi hp hw := by
    have := mono_wfs S
    have ht : ((trivialCofs S).rlp ⊓ equivalences S) p := ⟨hp.1, hw.1⟩
    rw [trivial_fibrations] at ht
    exact hasLiftingProperty_of_wfs i p (show Mono i from hi.1) ht
  cm5a := h
  cm5b := by
    change HasFactorization (monomorphisms (Over S)) ((trivialCofs S).rlp ⊓ equivalences S)
    rw [trivial_fibrations]
    exact (mono_wfs S).hasFactorization

/-- No additional hypotheses on fibrations, cofibrations or weak equivalences. -/
theorem model_spec (h : Factors S) : @IsContravariantModel S (model h) := by
  let _ := model h
  constructor
  · intro X Y i
    exact ⟨fun hi ↦ hi.1, fun hi ↦ ⟨hi⟩⟩
  · intro X
    let t : X ⟶ Over.mk (𝟙 S) := Over.homMk X.hom (Category.comp_id _)
    rw [isFibrant_iff_of_isTerminal t Over.mkIdTerminal, fibration_iff]
    exact terminal_iff X
  · intro X Y f _ hY
    let t : Y ⟶ Over.mk (𝟙 S) := Over.homMk Y.hom (Category.comp_id _)
    rw [isFibrant_iff_of_isTerminal t Over.mkIdTerminal, fibration_iff] at hY
    rw [fibration_iff]
    exact rlp_iff f ((terminal_iff Y).1 hY)

/-- Uniqueness uses only the first two clauses, independently of the test
for maps between fibrant objects. -/
theorem unique (h : Factors S) (M : ModelCategory (Over S))
    (hc : @cofibrations (Over S) _ M.categoryWithCofibrations = monomorphisms _)
    (hf : ∀ X, @IsFibrant (Over S) _ M.categoryWithFibrations _ X ↔ rightFibrations X.hom) :
    M = model h :=
  modelCategory_eq_of_cofibrations_of_isFibrant M (model h) hc fun X ↦
    (hf X).trans (@IsContravariantModel.fibrant S (model h) (model_spec h) X).symm

/-- Recognition in both directions with uniqueness already forced by the
cofibrations and fibrant objects. -/
theorem existsUnique_iff (S : SSet.{u}) :
    (∃! M : ModelCategory (Over S), @IsContravariantModel S M) ↔ Factors S := by
  constructor
  · rintro ⟨M, hM, _⟩
    let _ := M
    obtain ⟨hc, hw, hf⟩ := hM.classes
    unfold Factors
    rw [← hf]
    unfold trivialCofs equivalences
    rw [← hc, ← hw]
    exact M.cm5a
  · intro h
    refine ⟨model h, model_spec h, fun M hM ↦ ?_⟩
    exact unique h M hM.classes.1 hM.fibrant

section Small

open SSet
attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The simplicial slice is accessible at the universe of its homs. The
simplicial indexing category itself is small in universe zero. -/
theorem isAccessible_over (S : SSet.{u}) : IsAccessibleCategory.{u} (Over S) := by
  have : IsCardinalLocallyPresentable SSet.{u} Cardinal.aleph0.{u} := by
    rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
    refine ⟨ObjectProperty.ofObj stdSimplex.obj, inferInstance, ?_, ?_⟩
    · rw [ObjectProperty.isStrongGenerator_iff]
      constructor
      · intro A B f g h
        ext n x
        obtain ⟨a, rfl⟩ := yonedaEquiv.surjective x
        exact (SSet.yonedaEquiv_comp a f).symm.trans ((congrArg SSet.yonedaEquiv
          (h _ (ObjectProperty.ofObj_apply _ _) a)).trans (SSet.yonedaEquiv_comp a g))
      · intro A B i hi h
        rw [NatTrans.isIso_iff_isIso_app]
        rintro ⟨n⟩
        apply (CategoryTheory.isIso_iff_bijective _).2
        refine ⟨(mono_iff_injective _).1 inferInstance, ?_⟩
        intro y
        obtain ⟨a, ha⟩ := h _ (ObjectProperty.ofObj_apply _ n) (yonedaEquiv.symm y)
        exact ⟨yonedaEquiv a, (SSet.yonedaEquiv_comp a i).symm.trans
          ((congrArg SSet.yonedaEquiv ha).trans (Equiv.apply_symm_apply _ _))⟩
    · rintro _ ⟨n⟩
      exact (inferInstance : IsFinitelyPresentable.{u} (stdSimplex.obj n))
  have : IsAccessibleCategory.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  infer_instance

private theorem smallArgument (J : MorphismProperty (Over S)) [IsSmall.{u} J] :
    HasSmallObjectArgument.{u} J := by
  have := isAccessible_over S
  let dom := fun a : J.toSet ↦ a.val.left
  obtain ⟨κ, hκ, hdom⟩ := ObjectProperty.le_isCardinalPresentable.{u} (ObjectProperty.ofObj dom)
  have : Nonempty κ.ord.ToType := by simpa using hκ.out.ne_zero
  let _ : OrderBot κ.ord.ToType := WellFoundedLT.toOrderBot _
  refine ⟨κ, hκ, inferInstance, ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩⟩
  intro A B X Y i hi f hf
  have : IsCardinalPresentable A κ :=
    hdom A (ObjectProperty.ofObj_apply dom ⟨Arrow.mk i, hi⟩)
  have := preservesColimitsOfShape_of_isCardinalPresentable A κ κ.ord.ToType
  infer_instance

/-- A small family of trivial cofibrations which detects trivial fibrations
among equivalences generates the entire left class. -/
theorem eq_of_detection (J : MorphismProperty (Over S)) [IsSmall.{u} J]
    (sub : J ≤ trivialCofs S)
    (detect : ∀ ⦃A B : Over S⦄ (p : A ⟶ B), equivalences S p → J.rlp p →
      (monomorphisms SSet).rlp p.left) : trivialCofs S = J.rlp.llp := by
  have := smallArgument J
  have le : J.rlp.llp ≤ trivialCofs S := by
    rw [trivialCofs_eq_llp] at sub ⊢
    exact (antitone_llp (antitone_rlp sub)).trans (llp_rlp_llp _).le
  refine le_antisymm ?_ le
  intro A B i hi
  let d := factorizationData J.rlp.llp J.rlp i
  have hw := (equivalences S).of_precomp d.i d.p (le _ d.hi).2 (d.fac.symm ▸ hi.2)
  have := mono_wfs S
  have : HasLiftingProperty i d.p :=
    hasLiftingProperty_of_wfs i d.p hi.1 (show (monomorphisms SSet).rlp.over d.p from
      detect d.p hw d.hp)
  exact of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi

/-- Small generation as in 2.4.39 suffices for the missing factorization. -/
theorem factors_of_small_generation (J : MorphismProperty (Over S)) [IsSmall.{u} J]
    (eq : trivialCofs S = J.rlp.llp) : Factors S := by
  have := smallArgument J
  unfold Factors
  rw [eq, rlp_llp_rlp]
  infer_instance

open scoped Simplicial

/-- The actual generating boundary over the specified simplex. -/
abbrev boundaryOver {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ S) :=
  finalityTriangle (∂Δ[n]).ι σ

/-- A small set of equivalences through which every square from a boundary
to an equivalence factors in the arrow category. Only the middle arrow
must belong to the chosen set, with no condition on the two comparisons. -/
@[expose] def BoundarySolutionSet (S : SSet.{u}) : Prop :=
  ∃ (α : Type u) (w : α → Arrow (Over S)), (∀ a, equivalences S (w a).hom) ∧
    ∀ {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ S) {X Y : Over S} (p : X ⟶ Y),
      equivalences S p → ∀ b : CategoryTheory.Arrow.mk (boundaryOver σ) ⟶ CategoryTheory.Arrow.mk p,
        ∃ (a : α) (s : CategoryTheory.Arrow.mk (boundaryOver σ) ⟶ w a) (t : w a ⟶ CategoryTheory.Arrow.mk p), s ≫ t = b

-- Push the boundary out first, then factor the gap into a mono and a map
-- lifting against all monos. The composite out of the old source lies in T.
private theorem refine_square {i p : Arrow (Over S)} (hm : Mono i.hom)
    (hw : equivalences S p.hom) (b : i ⟶ p) :
    ∃ (j : Arrow (Over S)) (_ : trivialCofs S j.hom)
      (s : i ⟶ j) (t : j ⟶ p), s ≫ t = b := by
  have := mono_wfs S
  let f := pushout.desc b.right p.hom (Arrow.w b).symm
  let d := factorizationData (monomorphisms (Over S)) (monomorphisms SSet).rlp.over f
  let j := pushout.inr i.hom b.left ≫ d.i
  have fac : j ≫ d.p = p.hom := by
    dsimp only [j]
    rw [Category.assoc, d.fac, pushout.inr_desc]
  have hj : trivialCofs S j := by
    have h : (monomorphisms (Over S)).IsStableUnderCobaseChange := by
      rw [← llp_eq_of_wfs (monomorphisms (Over S)) (monomorphisms SSet).rlp.over]
      infer_instance
    have m : Mono (pushout.inr i.hom b.left) :=
      (monomorphisms (Over S)).of_isPushout (IsPushout.of_hasPushout i.hom b.left).flip hm
    have : Mono d.i := d.hi
    have w : equivalences S d.p := isIso_sliceComponents_map_of_isRightCofinal d.p
      (isRightCofinal_of_rlp_monomorphisms d.hp)
    exact ⟨show Mono j by dsimp only [j]; infer_instance,
      (equivalences S).of_postcomp j d.p w (fac.symm ▸ hw)⟩
  refine ⟨Arrow.mk j, hj, Arrow.homMk b.left (pushout.inl _ _ ≫ d.i) ?_,
    Arrow.homMk (𝟙 _) d.p ?_, ?_⟩
  · change b.left ≫ j = _
    dsimp only [j, CategoryTheory.Arrow.mk]
    rw [← Category.assoc, ← pushout.condition, Category.assoc]
  · exact (Category.id_comp _).trans fac.symm
  · apply Arrow.hom_ext
    · exact Category.comp_id _
    · change (pushout.inl i.hom b.left ≫ d.i) ≫ d.p = b.right
      rw [Category.assoc, d.fac, pushout.inl_desc]

private theorem boundary_test {U V : Over S} (p : U ⟶ V)
    (h : ∀ {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ S), HasLiftingProperty (boundaryOver σ) p) :
    (monomorphisms SSet).rlp p.left := by
  rw [SSet.rlp_monomorphisms]
  rintro A B i ⟨n⟩
  constructor
  intro f g sq
  let σ := g ≫ V.hom
  let a : Over.mk ((∂Δ[n]).ι ≫ σ) ⟶ U := Over.homMk f (by
    change f ≫ U.hom = (∂Δ[n]).ι ≫ g ≫ V.hom
    rw [← p.w, ← Category.assoc, sq.w, Category.assoc])
  let b : Over.mk σ ⟶ V := Over.homMk g rfl
  have t : CommSq a (boundaryOver σ) p b := ⟨Over.OverMorphism.ext sq.w⟩
  have := h σ
  exact CommSq.HasLift.mk' ⟨t.lift.left, congrArg Over.Hom.left t.fac_left,
    congrArg Over.Hom.left t.fac_right⟩

private theorem lift_of_factor {i : Arrow (Over S)} {p : X ⟶ Y}
    (b : i ⟶ CategoryTheory.Arrow.mk p) {j : Arrow (Over S)} (s : i ⟶ j)
    (t : j ⟶ CategoryTheory.Arrow.mk p) (hb : s ≫ t = b)
    (h : HasLiftingProperty j.hom p) :
    ∃ l : i.right ⟶ X, i.hom ≫ l = b.left ∧ l ≫ p = b.right := by
  subst b
  have sq : CommSq t.left j.hom p t.right := ⟨Arrow.w t⟩
  refine ⟨s.right ≫ sq.lift, ?_, ?_⟩
  · rw [← Category.assoc, ← Arrow.w s, Category.assoc, sq.fac_left]
    rfl
  · rw [Category.assoc, sq.fac_right]
    rfl

/-- A solution set only for boundary squares is sufficient. Refine each of
the small collection of squares to one through a trivial cofibration, then
use the small object argument on the resulting family. -/
theorem small_generation_of_solutionSet (h : BoundarySolutionSet S) :
    ∃ J : MorphismProperty (Over S), IsSmall.{u} J ∧ J ≤ trivialCofs S ∧
      trivialCofs S = J.rlp.llp := by
  obtain ⟨α, w, hw, cover⟩ := h
  let D := Σ (n : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ S) (a : α),
    CategoryTheory.Arrow.mk (boundaryOver σ) ⟶ w a
  choose j hj s t fac using fun d : D ↦ refine_square
    (i := CategoryTheory.Arrow.mk (boundaryOver d.2.1))
    (Over.mono_of_mono_left (boundaryOver d.2.1)) (hw d.2.2.1) d.2.2.2
  let J := ofHoms (fun d ↦ (j d).hom)
  have : IsSmall.{u} J := isSmall_ofHoms _
  have sub : J ≤ trivialCofs S := (ofHoms_le_iff _ _).2 hj
  refine ⟨J, inferInstance, sub, eq_of_detection J sub ?_⟩
  intro A B p hp lift
  apply boundary_test
  intro n σ
  constructor
  intro f g sq
  let b : CategoryTheory.Arrow.mk (boundaryOver σ) ⟶ CategoryTheory.Arrow.mk p :=
    Arrow.homMk f g sq.w
  obtain ⟨a, u, v, e⟩ := cover σ p hp b
  let d : D := ⟨n, σ, a, u⟩
  have eq : s d ≫ t d ≫ v = b := by
    rw [← Category.assoc, fac]
    exact e
  obtain ⟨l, hl, hr⟩ := lift_of_factor b (s d) (t d ≫ v) eq (lift _ (ofHoms.mk d))
  exact CommSq.HasLift.mk' ⟨l, hl, hr⟩

/-- The boundary solution set alone yields the remaining model axiom. -/
theorem factors_of_solutionSet (h : BoundarySolutionSet S) : Factors S := by
  obtain ⟨J, _, _, eq⟩ := small_generation_of_solutionSet h
  exact factors_of_small_generation J eq

end Small

end LeanFormalizations.Quasicategories.RightFibrationCategory.Contravariant
