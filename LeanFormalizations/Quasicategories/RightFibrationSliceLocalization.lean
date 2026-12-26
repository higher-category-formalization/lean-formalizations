module

public import LeanFormalizations.Quasicategories.RightFibrationComponentPushforward
import all LeanFormalizations.Quasicategories.RightFibrationComponentPushforward
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint
import Mathlib.CategoryTheory.Localization.Equivalence

/-!
# Right-fibration components as a localization of the simplicial slice

Over an arbitrary simplicial set, functorial right-anodyne replacement followed
by projection to components localizes the entire slice at right-anodyne maps.
For a two-out-of-three class containing these maps, agreement with pointwise
equivalences on right fibrations suffices for both localization and detection.

This supplies the ordinary slice comparison toward Cisinski 4.1.16 and 4.4.8.
Identifying a particular model structure's weak equivalences and transporting
the derived base-change transformations are separate steps.
-/

public section

open CategoryTheory MorphismProperty SSet
open CartesianMonoidalCategory (fst)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.RightFibrationCategory

open SimplicialComponents

noncomputable section

variable (S : SSet.{u})

/-- The strict inclusion of right fibrations into the slice. -/
@[expose] def sliceInclusion : RightFibrationCategory S ⥤ Over S :=
  ObjectProperty.ι (fun a : Over S ↦ rightFibrations a.hom)

/-- Slice triangles whose underlying map is right anodyne. -/
@[expose] def sliceRightAnodyne : MorphismProperty (Over S) :=
  rightAnodyneExtensions.inverseImage (Over.forget S)

private def arrows : Over S ⥤ Arrow SSet.{u} where
  obj X := Arrow.mk X.hom
  map f := Arrow.homMk f.left (𝟙 _) (f.w.trans (Category.comp_id _).symm)
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := Arrow.hom_ext _ _ rfl (Category.id_comp _).symm

private def fact :
    FunctorialFactorizationData rightAnodyneExtensions.{u} rightFibrations :=
  functorialFactorizationData _ _

/-- Factor the structure arrow functorially as a right anodyne and a right fibration. -/
def rightReplacement : Over S ⥤ RightFibrationCategory S where
  obj X := ⟨Over.mk (fact.p.app ((arrows S).obj X)), fact.hp _⟩
  map f := ⟨Over.homMk (fact.Z.map ((arrows S).map f))
    ((fact.p.naturality ((arrows S).map f)).trans (Category.comp_id _))⟩
  map_id X := InducedCategory.hom_ext (Over.OverMorphism.ext
    ((congrArg fact.Z.map ((arrows S).map_id X)).trans (fact.Z.map_id _)))
  map_comp f g := InducedCategory.hom_ext (Over.OverMorphism.ext
    ((congrArg fact.Z.map ((arrows S).map_comp f g)).trans (fact.Z.map_comp _ _)))

/-- The unit of right-fibrant replacement, over the original base. -/
def rightReplacementUnit : 𝟭 (Over S) ⟶ rightReplacement S ⋙ sliceInclusion S where
  app X := Over.homMk (fact.i.app ((arrows S).obj X)) fact.fac_app
  naturality _ _ f := Over.OverMorphism.ext (fact.i.naturality ((arrows S).map f))

theorem rightAnodyne_rightReplacementUnit (X : Over S) :
    rightAnodyneExtensions ((rightReplacementUnit S).app X).left :=
  fact.hi ((arrows S).obj X)

/-- Project right-fibrant replacements of arbitrary slice objects to components. -/
@[expose] def sliceComponents : Over S ⥤ ComponentCategory (RightFibrationCategory S) :=
  rightReplacement S ⋙ projection _

variable {S}

private theorem retract_component {D : Over S} {Y Z : RightFibrationCategory S}
    (i : D ⟶ Y.obj) (hi : rightAnodyneExtensions i.left)
    (f : Y ⟶ Z) (g : Z ⟶ Y) (h : i ≫ f.hom ≫ g.hom = i) :
    (projection _).map f ≫ (projection _).map g = 𝟙 _ := by
  rw [← Functor.map_comp, ← (projection _).map_id Y]
  apply restrict_injective i hi
  change SectionEnrichedSlice.HomotopicOver (i ≫ f.hom ≫ g.hom) (i ≫ 𝟙 Y.obj)
  rw [h, Category.comp_id]
  exact (SectionEnrichedSlice.component_eq_iff_homotopicOver _ _ Y.property).1 rfl

/-- Two right-anodyne units with common domain give an invertible comparison
on components, for every strict map commuting with the units. -/
theorem isIso_projection_comparison {D : Over S} {Y Z : RightFibrationCategory S}
    (i : D ⟶ Y.obj) (hi : rightAnodyneExtensions i.left)
    (f : Y ⟶ Z) (hj : rightAnodyneExtensions (i ≫ f.hom).left) :
    IsIso ((projection _).map f) := by
  let j := i ≫ f.hom
  have sq : CommSq i.left j.left Y.obj.hom Z.obj.hom := ⟨i.w.trans j.w.symm⟩
  obtain ⟨l⟩ := ((hj _ Y.property).sq_hasLift sq).exists_lift
  let g : Z ⟶ Y := ⟨Over.homMk l.l l.fac_right⟩
  have e : j ≫ g.hom = i := Over.OverMorphism.ext l.fac_left
  refine ⟨⟨(projection _).map g, retract_component i hi f g ?_,
    retract_component j hj g f ?_⟩⟩
  · rw [← Category.assoc]
    exact e
  · rw [← Category.assoc, e]

theorem isIso_sliceComponents_map_of_rightAnodyne {X Y : Over S} (f : X ⟶ Y)
    (hf : rightAnodyneExtensions f.left) : IsIso ((sliceComponents S).map f) := by
  apply isIso_projection_comparison _ (rightAnodyne_rightReplacementUnit S X)
    ((rightReplacement S).map f)
  change rightAnodyneExtensions
    ((rightReplacementUnit S).app X ≫ (rightReplacement S ⋙ sliceInclusion S).map f).left
  rw [← (rightReplacementUnit S).naturality f]
  exact rightFibrations.llp.comp_mem _ _ hf (rightAnodyne_rightReplacementUnit S Y)

variable (S)

/-- On a right fibration the projected unit identifies the two functors naturally. -/
def projectionIsoSliceComponents :
    projection (RightFibrationCategory S) ≅ sliceInclusion S ⋙ sliceComponents S := by
  let u (X : RightFibrationCategory S) : X ⟶ (rightReplacement S).obj X.obj :=
    ⟨(rightReplacementUnit S).app X.obj⟩
  have hu (X : RightFibrationCategory S) : IsIso ((projection _).map (u X)) := by
    apply isIso_projection_comparison (𝟙 X.obj) (rightFibrations.llp.id_mem X.obj.left)
    rw [Category.id_comp]
    exact rightAnodyne_rightReplacementUnit S X.obj
  refine NatIso.ofComponents (fun X ↦ @asIso _ _ _ _ ((projection _).map (u X)) (hu X)) ?_
  intro X Y f
  change (projection _).map f ≫ (projection _).map (u Y) =
    (projection _).map (u X) ≫ (projection _).map ((rightReplacement S).map f.hom)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (projection _).map (InducedCategory.hom_ext
    ((rightReplacementUnit S).naturality f.hom))

theorem projectionIsoSliceComponents_hom_app (X : RightFibrationCategory S) :
    (projectionIsoSliceComponents S).hom.app X =
      (projection _).map (show X ⟶ (rightReplacement S).obj X.obj from
        ⟨(rightReplacementUnit S).app X.obj⟩) := by rfl

variable {S} {D : Type*} [Category* D]

private theorem map_eq_over (F : Over S ⥤ D) (hF : (sliceRightAnodyne S).IsInvertedBy F)
    {X Y : Over S} {f g : X ⟶ Y} (h : SectionEnrichedSlice.HomotopicOver f g) :
    F.map f = F.map g := by
  obtain ⟨H, hS⟩ := h
  let C := Over.mk (fst X.left Δ[1] ≫ X.hom)
  let r : C ⟶ X := Over.homMk (fst X.left Δ[1]) rfl
  let i₀ : X ⟶ C := Over.homMk ι₀ (by simp [C])
  let i₁ : X ⟶ C := Over.homMk ι₁ (by simp [C])
  let k : C ⟶ Y := Over.homMk H.h hS
  have e₀ : i₀ ≫ r = 𝟙 X := Over.OverMorphism.ext (ι₀_fst _)
  have e₁ : i₁ ≫ r = 𝟙 X := Over.OverMorphism.ext (ι₁_fst _)
  have : IsIso (F.map i₁) := hF i₁ (rightAnodyneExtensions_terminalCylinderEndpoint _)
  have hr : F.map i₁ ≫ F.map r = 𝟙 _ := by rw [← F.map_comp, e₁, F.map_id]
  have : IsIso (F.map r) := IsIso.of_isIso_fac_left hr
  have ends : F.map i₀ = F.map i₁ := by
    rw [← cancel_mono (F.map r), ← F.map_comp, ← F.map_comp, e₀, e₁]
  have a : i₀ ≫ k = f := Over.OverMorphism.ext H.h₀
  have b : i₁ ≫ k = g := Over.OverMorphism.ext H.h₁
  rw [← a, ← b, F.map_comp, F.map_comp, ends]

private theorem inverts_restriction (F : Over S ⥤ D)
    (hF : (sliceRightAnodyne S).IsInvertedBy F) :
    (pointwiseEquivalences S).IsInvertedBy (sliceInclusion S ⋙ F) := by
  intro X Y f hf
  obtain ⟨r, h, k⟩ := (isIso_projection_map_iff f).1
    (isIso_projection_map_of_pointwiseEquivalences f hf)
  change IsIso (F.map f.hom)
  refine ⟨⟨F.map r.hom, ?_, ?_⟩⟩
  · rw [← F.map_comp]
    exact (map_eq_over F hF h).trans (F.map_id _)
  · rw [← F.map_comp]
    exact (map_eq_over F hF k).trans (F.map_id _)

private def unitIso (F : Over S ⥤ D) (hF : (sliceRightAnodyne S).IsInvertedBy F) :
    F ≅ rightReplacement S ⋙ sliceInclusion S ⋙ F :=
  NatIso.ofComponents (fun X ↦ @asIso _ _ _ _ (F.map ((rightReplacementUnit S).app X))
    (hF _ (rightAnodyne_rightReplacementUnit S X))) (by
      intro X Y f
      change F.map f ≫ F.map ((rightReplacementUnit S).app Y) =
        F.map ((rightReplacementUnit S).app X) ≫ F.map ((rightReplacement S ⋙ sliceInclusion S).map f)
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map ((rightReplacementUnit S).naturality f))

/-- Any class inverted by the component functor and containing all right-anodyne
triangles gives the same ordinary localization. -/
theorem sliceComponents_isLocalization_of_le (W : MorphismProperty (Over S))
    (hW : sliceRightAnodyne S ≤ W) (h : W.IsInvertedBy (sliceComponents S)) :
    (sliceComponents S).IsLocalization W := by
  have hQ : (sliceRightAnodyne S).IsInvertedBy W.Q := W.Q_inverts.of_le _ _ _ hW
  let P := projection (RightFibrationCategory S)
  let : P.IsLocalization (pointwiseEquivalences S) := projection_isLocalization S
  let F := sliceInclusion S ⋙ W.Q
  let G := Localization.lift F (inverts_restriction W.Q hQ) P
  let L := Localization.Construction.lift (sliceComponents S) h
  refine ⟨h, Localization.isEquivalence W.Q W P (pointwiseEquivalences S)
    (sliceComponents S) L F G ?_ ?_⟩
  · exact Functor.associator (rightReplacement S) P G ≪≫
      Functor.isoWhiskerLeft _ (Localization.fac F (inverts_restriction W.Q hQ) P) ≪≫
      (unitIso W.Q hQ).symm
  · exact Functor.associator (sliceInclusion S) W.Q L ≪≫
      Functor.isoWhiskerLeft _ (eqToIso (Localization.Construction.fac _ h)) ≪≫
      (projectionIsoSliceComponents S).symm

/-- The ordinary localization of the entire slice at right-anodyne maps. -/
theorem sliceComponents_isLocalization (S : SSet.{u}) :
    (sliceComponents S).IsLocalization (sliceRightAnodyne S) :=
  sliceComponents_isLocalization_of_le _ le_rfl fun _ _ f hf ↦
    isIso_sliceComponents_map_of_rightAnodyne f hf

variable (W : MorphismProperty (Over S)) [W.HasTwoOutOfThreeProperty]
    (hW : sliceRightAnodyne S ≤ W)
    (hR : ∀ {X Y : RightFibrationCategory S} (f : X ⟶ Y),
      W f.hom ↔ pointwiseEquivalences S f)

include hW hR in
/-- Detect slice equivalences by testing the actual replaced triangle on strict fibers. -/
theorem iff_pointwise_rightReplacement_map {X Y : Over S} (f : X ⟶ Y) :
    W f ↔ pointwiseEquivalences S ((rightReplacement S).map f) := by
  rw [← hR]
  have u (Z : Over S) : W ((rightReplacementUnit S).app Z) :=
    hW _ (rightAnodyne_rightReplacementUnit S Z)
  have e : f ≫ (rightReplacementUnit S).app Y =
      (rightReplacementUnit S).app X ≫ ((rightReplacement S).map f).hom :=
    (rightReplacementUnit S).naturality f
  exact ⟨fun hf ↦ W.of_precomp _ _ (u X) (e ▸ W.comp_mem _ _ hf (u Y)),
    fun hf ↦ W.of_postcomp _ _ (u Y) (e.symm ▸ W.comp_mem _ _ (u X) hf)⟩

include hW hR in
/-- Agreement on right fibrations suffices for localization at W. -/
theorem sliceComponents_isLocalization_of_pointwise :
    (sliceComponents S).IsLocalization W :=
  sliceComponents_isLocalization_of_le W hW fun _ _ f hf ↦
    isIso_projection_map_of_pointwiseEquivalences _
      ((iff_pointwise_rightReplacement_map W hW hR f).1 hf)

end

end LeanFormalizations.Quasicategories.RightFibrationCategory
