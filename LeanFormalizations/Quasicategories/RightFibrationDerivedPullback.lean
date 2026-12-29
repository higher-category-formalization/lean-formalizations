module

public import LeanFormalizations.Quasicategories.RightFibrationSliceLocalization
public import LeanFormalizations.Quasicategories.ProperRightReplacement
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import all LeanFormalizations.Quasicategories.RightFibrationComponentPushforward
import all LeanFormalizations.Quasicategories.ProperRightReplacement

/-!
# Right derived pullback on the ordinary localization of the slice

Over arbitrary simplicial bases, pullback of right fibrations on components
is the total right derived functor of strict pullback followed by localization.
The comparison is represented by any extension of the pulled-back unit. At
proper objects (opposite smooth in HTT) it is invertible.

This gives the derived restriction step toward Cisinski 4.4.8. Identifying
the contravariant model structure and comparing its derived mates with the
component mates are separate questions.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open CategoryTheory.Functor

universe u v w

namespace LeanFormalizations.Quasicategories.RightFibrationCategory

open SimplicialComponents

noncomputable section

variable {S T : SSet.{u}} (t : T ⟶ S)

/-- A strict representative extending the pullback of the actual replacement unit exists. -/
theorem exists_pullbackComparison (E : Over S) :
    ∃ c : (rightReplacement T).obj ((Over.pullback t).obj E) ⟶
        (pullbackOrdinary t).obj ((rightReplacement S).obj E),
      (rightReplacementUnit T).app ((Over.pullback t).obj E) ≫ c.hom =
        (Over.pullback t).map ((rightReplacementUnit S).app E) :=
  exists_rightReplacementComparison t (R := (rightReplacement S).obj E)
    ((rightReplacementUnit S).app E)
    (R' := (rightReplacement T).obj ((Over.pullback t).obj E))
    _ (rightAnodyne_rightReplacementUnit T _)

private def rep (E : Over S) := (exists_pullbackComparison t E).choose

private theorem rep_fac (E : Over S) :
    (rightReplacementUnit T).app ((Over.pullback t).obj E) ≫ (rep t E).hom =
      (Over.pullback t).map ((rightReplacementUnit S).app E) :=
  (exists_pullbackComparison t E).choose_spec

private theorem projection_ext {E : Over T} {X : RightFibrationCategory T}
    (f g : (rightReplacement T).obj E ⟶ X)
    (h : (rightReplacementUnit T).app E ≫ f.hom = (rightReplacementUnit T).app E ≫ g.hom) :
    (projection _).map f = (projection _).map g := by
  apply restrict_injective _ (rightAnodyne_rightReplacementUnit T E)
  erw [h]
  exact (SectionEnrichedSlice.component_eq_iff_homotopicOver _ _ X.property).1 rfl

private theorem unit_naturality {E E' : Over S} (f : E ⟶ E') :
    f ≫ (rightReplacementUnit S).app E' =
      (rightReplacementUnit S).app E ≫ ((rightReplacement S).map f).hom :=
  (rightReplacementUnit S).naturality f

/-- The comparison from localized strict pullback to restriction after localization.
Naturality holds on components without choosing a natural family of strict lifts. -/
def pullbackComparison :
    Over.pullback t ⋙ sliceComponents T ⟶
      sliceComponents S ⋙ componentFunctor (pullbackFunctor t) where
  app E := (projection (RightFibrationCategory T)).map (rep t E)
  naturality E E' f := by
    let P := projection (RightFibrationCategory T)
    change P.map ((rightReplacement T).map ((Over.pullback t).map f)) ≫
        P.map (rep t E') =
      P.map (rep t E) ≫ (componentFunctor (pullbackFunctor t)).map
        ((projection (RightFibrationCategory S)).map ((rightReplacement S).map f))
    erw [pullbackComponents_map_projection ((rightReplacement S).map f) t,
      ← P.map_comp, ← P.map_comp]
    apply projection_ext
    change (rightReplacementUnit T).app _ ≫
        ((rightReplacement T).map ((Over.pullback t).map f)).hom ≫ (rep t E').hom =
      (rightReplacementUnit T).app _ ≫ (rep t E).hom ≫
        (Over.pullback t).map ((rightReplacement S).map f).hom
    erw [← Category.assoc, ← unit_naturality, Category.assoc, rep_fac,
      ← Category.assoc, rep_fac, ← map_comp, ← map_comp, unit_naturality]
    rfl

/-- Every strict extension gives the actual component of the comparison. -/
theorem pullbackComparison_app (E : Over S)
    (c : (rightReplacement T).obj ((Over.pullback t).obj E) ⟶
        (pullbackOrdinary t).obj ((rightReplacement S).obj E))
    (hc : (rightReplacementUnit T).app ((Over.pullback t).obj E) ≫ c.hom =
      (Over.pullback t).map ((rightReplacementUnit S).app E)) :
    (pullbackComparison t).app E = (projection (RightFibrationCategory T)).map c := by
  exact projection_ext (rep t E) c ((rep_fac t E).trans hc.symm)

/-- If pullback along the structure map of E preserves left anodynes, the comparison
is invertible at E. No condition on the restricting map t is needed. -/
theorem isIso_pullbackComparison_app_of_proper (E : Over S)
    (he : smoothMaps (opFunctor.map E.hom)) : IsIso ((pullbackComparison t).app E) := by
  obtain ⟨c, hc⟩ := exists_pullbackComparison t E
  rw [pullbackComparison_app t E c hc]
  exact (properRightReplacementComparison t he _ (rightAnodyne_rightReplacementUnit S E)
    _ (rightAnodyne_rightReplacementUnit T _) c hc).2

theorem isIso_pullbackComparison_app_of_rightFibration (X : RightFibrationCategory S) :
    IsIso ((pullbackComparison t).app X.obj) :=
  isIso_pullbackComparison_app_of_proper t X.obj (proper_of_right X)

section

variable {D : Type v} [Category.{w} D]
    {F : Over S ⥤ D} {G : ComponentCategory (RightFibrationCategory S) ⥤ D}
    (α : F ⟶ sliceComponents S ⋙ G)

private theorem restricted_localization (S : SSet.{u}) :
    (sliceInclusion S ⋙ sliceComponents S).IsLocalization (pointwiseEquivalences S) := by
  let := projection_isLocalization S
  exact Functor.IsLocalization.of_iso _ (projectionIsoSliceComponents S)

-- On right fibrations the extension is obtained by inverting the comparison.
-- Precomposition with the restricted localization is fully faithful.
private theorem exists_desc {H : ComponentCategory (RightFibrationCategory S) ⥤ D}
    (β : F ⟶ sliceComponents S ⋙ H)
    (h : ∀ X : RightFibrationCategory S, IsIso (α.app X.obj)) :
    ∃ γ : G ⟶ H, α ≫ Functor.whiskerLeft (sliceComponents S) γ = β := by
  let J := sliceInclusion S ⋙ sliceComponents S
  let : J.IsLocalization (pointwiseEquivalences S) := restricted_localization S
  let U := (whiskeringLeft _ _ D).obj J
  have : U.Full := Localization.full_whiskeringLeft J (pointwiseEquivalences S) D
  let a := Functor.whiskerLeft (sliceInclusion S) α
  have : ∀ X, IsIso (a.app X) := h
  have : IsIso a := NatIso.isIso_of_isIso_app a
  let b : U.obj G ⟶ U.obj H := inv a ≫ Functor.whiskerLeft (sliceInclusion S) β
  let γ := U.preimage b
  have e (X : RightFibrationCategory S) :
      α.app X.obj ≫ γ.app ((sliceComponents S).obj X.obj) = β.app X.obj := by
    have eq : a ≫ U.map γ = Functor.whiskerLeft (sliceInclusion S) β := by
      rw [show U.map γ = b from U.map_preimage b]
      exact IsIso.hom_inv_id_assoc a _
    exact congr_app eq X
  refine ⟨γ, ?_⟩
  ext E
  let i := (rightReplacementUnit S).app E
  have : IsIso ((sliceComponents S).map i) :=
    isIso_sliceComponents_map_of_rightAnodyne i (rightAnodyne_rightReplacementUnit S E)
  have : IsIso ((sliceComponents S ⋙ H).map i) := H.map_isIso _
  rw [← cancel_mono ((sliceComponents S ⋙ H).map i), ← NatTrans.naturality,
    ← β.naturality]
  exact congrArg (F.map i ≫ ·) (e ((rightReplacement S).obj E))

private theorem kanExtension_of_isIso_on_rightFibrations
    (h : ∀ X : RightFibrationCategory S, IsIso (α.app X.obj)) :
    G.IsLeftKanExtension α := by
  let J := sliceInclusion S ⋙ sliceComponents S
  let : J.IsLocalization (pointwiseEquivalences S) := restricted_localization S
  refine ⟨⟨IsInitial.ofUniqueHom (fun Y ↦ StructuredArrow.homMk
    (exists_desc α Y.hom h).choose (exists_desc α Y.hom h).choose_spec) ?_⟩⟩
  intro Y m
  apply StructuredArrow.hom_ext
  apply Localization.natTrans_ext J (pointwiseEquivalences S)
  intro X
  have : IsIso (α.app X.obj) := h X
  apply (cancel_epi (α.app X.obj)).1
  exact congr_app (m.w.trans (exists_desc α Y.hom h).choose_spec.symm) X.obj

/-- The Kan extension computing derived pullback is preserved under any further
postcomposition. -/
theorem pullbackComponents_isLeftKanExtension_whisker (K :
    ComponentCategory (RightFibrationCategory T) ⥤ D) :
    (componentFunctor (pullbackFunctor t) ⋙ K).IsLeftKanExtension
      (Functor.whiskerRight (pullbackComparison t) K ≫
        (Functor.associator _ _ _).hom) := by
  apply kanExtension_of_isIso_on_rightFibrations
  intro X
  have := isIso_pullbackComparison_app_of_rightFibration t X
  change IsIso (K.map ((pullbackComparison t).app X.obj) ≫ 𝟙 _)
  rw [Category.comp_id]
  infer_instance

end

/-- The actual component pullback is a right derived functor for any class at
which the slice component functor exhibits localization. -/
theorem pullbackComponents_isRightDerivedFunctor (W : MorphismProperty (Over S))
    [(sliceComponents S).IsLocalization W] :
    (componentFunctor (pullbackFunctor t)).IsRightDerivedFunctor (pullbackComparison t) W :=
  ⟨kanExtension_of_isIso_on_rightFibrations (pullbackComparison t)
    (isIso_pullbackComparison_app_of_rightFibration t)⟩

/-- Unconditional specialization to the localization at right-anodyne triangles. -/
theorem pullbackComponents_isRightDerivedFunctor_rightAnodyne :
    letI := sliceComponents_isLocalization S
    (componentFunctor (pullbackFunctor t)).IsRightDerivedFunctor (pullbackComparison t)
      (sliceRightAnodyne S) := by
  let := sliceComponents_isLocalization S
  exact pullbackComponents_isRightDerivedFunctor t _

end

end LeanFormalizations.Quasicategories.RightFibrationCategory
