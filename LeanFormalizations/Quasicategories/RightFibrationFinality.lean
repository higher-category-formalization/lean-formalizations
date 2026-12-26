module

public import LeanFormalizations.Quasicategories.RightFibrationSmoothBaseChange
public import LeanFormalizations.Quasicategories.CofinalComposition
public import Mathlib.CategoryTheory.SmallObject.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import all LeanFormalizations.Quasicategories.OneSidedFactorizations
import LeanFormalizations.Quasicategories.VertexFiberMapCriterion
import all LeanFormalizations.Quasicategories.SmoothVertexCriterion

/-!
# Finality in the slice localization

Compare [Cisinski 4.1.8–11, printed p. 140, 30 July 2026](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=156).
The universal triangle test in the component localization is precisely
section-space right cofinality. A single right-fibration target suffices.
The comparison with a specified class of weak equivalences needs only the
two-out-of-three, right-anodyne and fiber hypotheses of the slice comparison.
Instantiation for the Book's contravariant model remains separate.
-/

public section

open CategoryTheory MorphismProperty SSet

universe u

namespace LeanFormalizations.Quasicategories

variable {A B C : SSet.{u}}

/-- Match the lifting predicate in the cancellation theorem with the
saturated right-horn class of Cisinski 3.4.1 (printed p. 98). -/
theorem rightAnodyne_eq_rightHornCells :
    rightAnodyneExtensions.{u} =
      (transfiniteCompositions.{u} (coproducts.{u} rightHornInclusions.{u}).pushouts).retracts := by
  have : HasSmallObjectArgument.{u} rightHornInclusions.{u} :=
    hornSubfamilyHasSmallObjectArgument _ (fun _ _ _ ⟨i, _⟩ ↦ modelCategoryQuillen.horn_ι_mem_J _ i)
  exact llp_rlp_of_hasSmallObjectArgument rightHornInclusions

/-- The mono case of Cisinski 4.1.9 for the section-space test. -/
theorem rightAnodyne_iff_isRightCofinal (f : A ⟶ B) [Mono f] :
    rightAnodyneExtensions f ↔ IsRightCofinal f :=
  ⟨isRightCofinal_of_rightAnodyne, rightAnodyne_of_cofinal_mono f⟩

/-- Cisinski 4.1.10. Cancel the given right-anodyne first monomorphism. -/
theorem rightAnodyne_iff_comp_of_rightAnodyne (f : A ⟶ B) (g : B ⟶ C)
    [Mono f] [Mono g] (hf : rightAnodyneExtensions f) :
    rightAnodyneExtensions g ↔ rightAnodyneExtensions (f ≫ g) := by
  rw [rightAnodyne_iff_isRightCofinal, rightAnodyne_iff_isRightCofinal,
    isRightCofinal_comp_iff_of_rightAnodyne hf]

/-- In the factorization criterion the second map lifts against *all* monos. -/
theorem isRightCofinal_iff_exists_factorization (f : A ⟶ B) :
    IsRightCofinal f ↔ ∃ (T : SSet.{u}) (i : A ⟶ T) (p : T ⟶ B),
      i ≫ p = f ∧ rightAnodyneExtensions i ∧ (monomorphisms SSet.{u}).rlp p := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · let F := factorizationData rightAnodyneExtensions rightFibrations f
    exact ⟨_, F.i, F.p, F.fac, F.hi, (isRightCofinal_iff_rlp_rightFactor f F).1 h⟩
  · rintro ⟨T, i, p, rfl, hi, hp⟩
    exact (isRightCofinal_comp_iff_of_rightAnodyne hi p).2 (isRightCofinal_of_rlp_monomorphisms hp)

/-- The three closure conditions in 4.1.9 characterize section-space right
cofinality. Cancellation assumes membership of the first factor and composite. -/
theorem isLeast_isRightCofinal :
    IsLeast {W : MorphismProperty SSet.{u} | W.IsStableUnderComposition ∧
      W.HasOfPrecompProperty W ∧ rightAnodyneExtensions ≤ W}
      (fun _ _ f ↦ IsRightCofinal f) := by
  refine ⟨⟨⟨fun _ _ hf hg ↦ IsRightCofinal.comp hf hg⟩,
    ⟨fun _ g hf h ↦ (isRightCofinal_comp_iff hf g).1 h⟩,
    fun _ _ _ h ↦ isRightCofinal_of_rightAnodyne h⟩, ?_⟩
  rintro W ⟨hc, hk, hw⟩ X Y f hf
  obtain ⟨T, i, p, rfl, hi, hp⟩ := (isRightCofinal_iff_exists_factorization f).1 hf
  obtain ⟨s, _, hs, _⟩ := exists_coherentSection_of_rlp_monomorphisms hp
  apply W.comp_mem _ _ (hw _ hi)
  apply W.of_precomp s p (hw _ (rightAnodyneExtensions_of_section hp s hs))
  rw [hs]
  exact hw _ (rightFibrations.llp.id_mem _)

namespace RightFibrationCategory

open SimplicialComponents

variable {X Y : Over C}

/-- Every triangle with a right-cofinal underlying map is inverted, even
without a fibrancy assumption on its target. -/
theorem isIso_sliceComponents_map_of_isRightCofinal (f : X ⟶ Y) (hf : IsRightCofinal f.left) :
    IsIso ((sliceComponents C).map f) := by
  obtain ⟨T, i, p, e, hi, hp⟩ := (isRightCofinal_iff_exists_factorization f.left).1 hf
  obtain ⟨s, _, hs, _⟩ := exists_coherentSection_of_rlp_monomorphisms hp
  let Z := Over.mk (p ≫ Y.hom)
  let a : X ⟶ Z := Over.homMk i (by
    change i ≫ p ≫ Y.hom = X.hom
    rw [← Category.assoc, e, f.w])
  let b : Z ⟶ Y := Over.homMk p rfl
  let r : Y ⟶ Z := Over.homMk s (by
    change s ≫ p ≫ Y.hom = Y.hom
    rw [← Category.assoc, hs, Category.id_comp])
  have : IsIso ((sliceComponents C).map a) := isIso_sliceComponents_map_of_rightAnodyne a hi
  have : IsIso ((sliceComponents C).map r) := isIso_sliceComponents_map_of_rightAnodyne r
    (rightAnodyneExtensions_of_section hp s hs)
  rw [← show a ≫ b = f from Over.OverMorphism.ext e, Functor.map_comp,
    isIso_comp_left_iff, ← isIso_comp_left_iff ((sliceComponents C).map r),
    ← Functor.map_comp, show r ≫ b = 𝟙 Y from Over.OverMorphism.ext hs, (sliceComponents C).map_id]
  infer_instance

/-- The single-target test (4.1.11) for an actual slice morphism. Only the
structure arrow of its codomain is required to be a right fibration. -/
theorem isIso_sliceComponents_map_iff_isRightCofinal (f : X ⟶ Y) (hY : rightFibrations Y.hom) :
    IsIso ((sliceComponents C).map f) ↔ IsRightCofinal f.left := by
  refine ⟨fun h ↦ ?_, isIso_sliceComponents_map_of_isRightCofinal f⟩
  let F := factorizationData rightAnodyneExtensions rightFibrations f.left
  let Z : RightFibrationCategory C :=
    ⟨Over.mk (F.p ≫ Y.hom), rightFibrations.comp_mem _ _ F.hp hY⟩
  let a : X ⟶ Z.obj := Over.homMk F.i (by
    change F.i ≫ F.p ≫ Y.hom = X.hom
    rw [← Category.assoc, F.fac, f.w])
  let b : Z ⟶ (⟨Y, hY⟩ : RightFibrationCategory C) := ⟨Over.homMk F.p rfl⟩
  have : IsIso ((sliceComponents C).map a) := isIso_sliceComponents_map_of_rightAnodyne a F.hi
  rw [← show a ≫ b.hom = f from Over.OverMorphism.ext F.fac, Functor.map_comp,
    isIso_comp_left_iff] at h
  apply (isRightCofinal_iff_rlp_rightFactor f.left F).2
  apply (rlp_monomorphisms_iff_vertexFiberMap_homotopyInverse _ Y.hom F.p rfl F.hp hY).2
  apply (pointwiseEquivalences_iff_isIso_projection_map b).2
  let e := projectionIsoSliceComponents C
  have : IsIso (e.hom.app ⟨Y, hY⟩) := (e.app ⟨Y, hY⟩).isIso_hom
  have : IsIso (e.hom.app Z) := (e.app Z).isIso_hom
  apply (isIso_comp_right_iff ((projection _).map b) (e.hom.app ⟨Y, hY⟩)).1
  exact (e.hom.naturality b).symm ▸
    (isIso_comp_left_iff (e.hom.app Z) ((sliceInclusion C ⋙ sliceComponents C).map b)).2 h

/-- The triangle tested in Cisinski 4.1.8, with arbitrary postcomposition. -/
abbrev finalityTriangle (f : A ⟶ B) (p : B ⟶ C) : Over.mk (f ≫ p) ⟶ Over.mk p :=
  Over.homMk f rfl

/-- Testing every postcomposition in the slice localization is equivalent
to the section-space definition of right cofinality. -/
theorem isRightCofinal_iff_forall_sliceComponents (f : A ⟶ B) :
    IsRightCofinal f ↔ ∀ (S : SSet.{u}) (p : B ⟶ S),
      IsIso ((sliceComponents S).map (finalityTriangle f p)) :=
  ⟨fun h _ _ ↦ isIso_sliceComponents_map_of_isRightCofinal _ h, fun h ↦
    (isIso_sliceComponents_map_iff_isRightCofinal (finalityTriangle f (𝟙 B))
      (rightFibrations.id_mem _)).1 (h B (𝟙 B))⟩

/-- Membership in a class as in the slice comparison can be checked on
the actual image of the triangle in the component category. -/
theorem iff_isIso_sliceComponents_map (W : MorphismProperty (Over C))
    [W.HasTwoOutOfThreeProperty] (hW : sliceRightAnodyne C ≤ W)
    (hR : ∀ {U V : RightFibrationCategory C} (i : U ⟶ V),
      W i.hom ↔ pointwiseEquivalences C i) (f : X ⟶ Y) :
    W f ↔ IsIso ((sliceComponents C).map f) :=
  (iff_pointwise_rightReplacement_map W hW hR f).trans
    (pointwiseEquivalences_iff_isIso_projection_map _)

/-- The universal test with a specified family of slice classes. The
hypotheses only compare those classes on right anodynes and right fibrations. -/
theorem isRightCofinal_iff_forall_mem (W : ∀ S : SSet.{u}, MorphismProperty (Over S))
    [∀ S, (W S).HasTwoOutOfThreeProperty] (hW : ∀ S, sliceRightAnodyne S ≤ W S)
    (hR : ∀ S, ∀ {U V : RightFibrationCategory S} (i : U ⟶ V),
      W S i.hom ↔ pointwiseEquivalences S i) (f : A ⟶ B) :
    IsRightCofinal f ↔ ∀ (S : SSet.{u}) (p : B ⟶ S), W S (finalityTriangle f p) :=
  (isRightCofinal_iff_forall_sliceComponents f).trans (forall_congr' fun S ↦
    forall_congr' fun p ↦ (iff_isIso_sliceComponents_map (W S) (hW S) (hR S)
      (finalityTriangle f p)).symm)

/-- Detect the identity component of (4.4.8.6) by a single triangle on each
horizontal leg. The two detecting bases may be unrelated. -/
theorem isIso_baseChange_identity_iff_sliceComponents
    {A' B' D : SSet.{u}} {a : A' ⟶ A} {q : A' ⟶ B'} {p : A ⟶ B} {b : B' ⟶ B}
    (sq : IsPullback a q p b) (r : A ⟶ C) (s : B ⟶ D)
    (hr : rightFibrations r) (hs : rightFibrations s)
    (hb : IsIso ((sliceComponents D).map (finalityTriangle b s))) :
    IsIso ((derivedComponentBaseChange sq.flip.w).app ((projection _).obj (identityFibration B'))) ↔
      IsIso ((sliceComponents C).map (finalityTriangle a r)) :=
  (isIso_baseChange_identity_iff sq
    ((isIso_sliceComponents_map_iff_isRightCofinal (finalityTriangle b s) hs).1 hb)).trans
    (isIso_sliceComponents_map_iff_isRightCofinal (finalityTriangle a r) hr).symm

end RightFibrationCategory

end LeanFormalizations.Quasicategories
