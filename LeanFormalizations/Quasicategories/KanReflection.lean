module

public import LeanFormalizations.Quasicategories.CategoricalLocalizationHoms
public import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
public import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Localization.Composition

/-!
# The ordinary Kan reflection

After localizing simplicial sets at categorical equivalences, the homotopy
category of Kan complexes is a reflective full subcategory. The unit is the
image of the anodyne Kan replacement map.

This gives the ordinary homotopy-category statement in
[HTT Remark 1.2.5.6](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap1sec2-language.tex#L641-L666).
The comparison with geometric weak homotopy equivalences and the Quillen
adjunction between the two model structures remain separate.
-/

public section

open CategoryTheory MonoidalClosed SSet
open scoped SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories.KanHomotopyCategory

universe u

namespace LeanFormalizations.Quasicategories
noncomputable section

/-- Send a homotopy class of maps between Kan complexes to the image of
any representative under categorical localization. -/
@[expose]
def kanHomotopyInclusion :
    KanHomotopyCategory.{u} ⥤ categoricalEquivalences.{u}.Localization where
  obj X := categoricalEquivalences.Q.obj X.obj
  map {X Y} f := Quot.lift (fun g : X.obj ⟶ Y.obj ↦ categoricalEquivalences.Q.map g)
    (fun g h H ↦ (categoricalLocalization_map_eq_iff _ g h).mpr
      ((functionSpaceIsoClass_eq_iff_homotopy_of_kan g h).mpr H)) f
  map_id X := categoricalEquivalences.Q.map_id X.obj
  map_comp f g := by
    obtain ⟨f, rfl⟩ := Quot.mk_surjective f
    obtain ⟨g, rfl⟩ := Quot.mk_surjective g
    exact categoricalEquivalences.Q.map_comp f g

@[simp]
theorem kanHomotopyInclusion_map_classOf {K T : KanHomotopyCategory.{u}} (f : K.obj ⟶ T.obj) :
    kanHomotopyInclusion.map (classOf f) = categoricalEquivalences.Q.map f := rfl

instance kanHomotopyInclusion_full : kanHomotopyInclusion.{u}.Full where
  map_surjective {K T} f := by
    obtain ⟨g, hg⟩ :=
      categoricalLocalization_map_surjective categoricalEquivalences.Q K.obj T.obj f
    exact ⟨classOf g, hg⟩

instance kanHomotopyInclusion_faithful : kanHomotopyInclusion.{u}.Faithful where
  map_injective {K T} f g h := by
    obtain ⟨f, rfl⟩ := Quot.mk_surjective f
    obtain ⟨g, rfl⟩ := Quot.mk_surjective g
    exact (classOf_eq_iff_homotopy f g).mpr
      ((functionSpaceIsoClass_eq_iff_homotopy_of_kan f g).mp
        ((categoricalLocalization_map_eq_iff categoricalEquivalences.Q f g).mp h))

private theorem bijective_pre_kanReplacementUnit (A T : SSet.{u}) [T.KanComplex] :
    Function.Bijective (fun f : categoricalEquivalences.Q.obj (kanReplacement.obj A) ⟶
      categoricalEquivalences.Q.obj T ↦
      categoricalEquivalences.Q.map (kanReplacementUnit.app A) ≫ f) := by
  apply (Function.Bijective.of_comp_iff'
    (categoricalLocalizationHomEquiv categoricalEquivalences.Q A T).bijective _).mp
  simp only [Function.comp_def, categoricalLocalizationHomEquiv_pre]
  exact (bijective_hoIsoClasses_of_rlp_monomorphisms
    ((anodyneExtensions_kanReplacementUnit A).rlp_pre (Q := T))).comp
      (categoricalLocalizationHomEquiv categoricalEquivalences.Q (kanReplacement.obj A) T).bijective

/-- Lift the Kan replacement functor through categorical localization. -/
@[expose]
def kanReflection : categoricalEquivalences.{u}.Localization ⥤ KanHomotopyCategory.{u} :=
  Localization.Construction.lift toKanHomotopyCategory
    (fun _ _ _ hf ↦ isIso_toKanHomotopyCategory_map_of_categoricalEquivalences hf)

/-- The reflector computes the original functor on all simplicial sets and maps. -/
@[simp]
theorem categoricalLocalization_comp_kanReflection :
    categoricalEquivalences.{u}.Q ⋙ kanReflection = toKanHomotopyCategory :=
  Localization.Construction.fac _ _

@[simp]
theorem kanReflection_map {A B : SSet.{u}} (f : A ⟶ B) :
    kanReflection.map (categoricalEquivalences.Q.map f) = toKanHomotopyCategory.map f := by
  simpa only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp] using!
    CategoryTheory.Functor.congr_hom categoricalLocalization_comp_kanReflection f

private def reflectionUnit :
    𝟭 categoricalEquivalences.{u}.Localization ⟶ kanReflection ⋙ kanHomotopyInclusion :=
  Localization.Construction.natTransExtension (W := categoricalEquivalences)
    { app := fun A ↦ categoricalEquivalences.Q.map (kanReplacementUnit.app A)
      naturality := by
        intro A B f
        simp only [Functor.comp_map, Functor.id_map, kanReflection_map]
        change categoricalEquivalences.Q.map f ≫
          categoricalEquivalences.Q.map (kanReplacementUnit.app B) =
          categoricalEquivalences.Q.map (kanReplacementUnit.app A) ≫ categoricalEquivalences.Q.map
            (kanReplacement.map f)
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg categoricalEquivalences.Q.map (kanReplacementUnit.naturality f) }

private theorem reflectionUnit_app (A : SSet.{u}) :
    reflectionUnit.app (categoricalEquivalences.Q.obj A) =
      categoricalEquivalences.Q.map (kanReplacementUnit.app A) := by
  rw [reflectionUnit, Localization.Construction.natTransExtension_app,
    Localization.Construction.NatTransExtension.app_eq]
  rfl

private def reflectionHomEquiv (X : categoricalEquivalences.{u}.Localization)
    (K : KanHomotopyCategory.{u}) :
    (kanReflection.obj X ⟶ K) ≃ (X ⟶ kanHomotopyInclusion.obj K) :=
  Equiv.ofBijective (fun f ↦ reflectionUnit.app X ≫ kanHomotopyInclusion.map f) (by
    obtain ⟨A, rfl⟩ := (Localization.Construction.objEquiv categoricalEquivalences).surjective X
    change Function.Bijective (fun f : kanReflection.obj (categoricalEquivalences.Q.obj A) ⟶ K ↦
      reflectionUnit.app (categoricalEquivalences.Q.obj A) ≫ kanHomotopyInclusion.map f)
    rw [reflectionUnit_app]
    exact (bijective_pre_kanReplacementUnit A K.obj).comp
      ⟨kanHomotopyInclusion.map_injective, kanHomotopyInclusion.map_surjective⟩)

private theorem reflectionHomEquiv_apply (X : categoricalEquivalences.{u}.Localization)
    (K : KanHomotopyCategory.{u}) (f : kanReflection.obj X ⟶ K) :
    reflectionHomEquiv X K f = reflectionUnit.app X ≫ kanHomotopyInclusion.map f := rfl

/-- Ordinary Kan reflection after categorical localization. -/
def kanReflectionAdjunction : kanReflection.{u} ⊣ kanHomotopyInclusion.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := reflectionHomEquiv
      homEquiv_naturality_left_symm := by
        intro X Y K f g
        rw [Equiv.symm_apply_eq, reflectionHomEquiv_apply, Functor.map_comp, ← Category.assoc,
          ← Functor.comp_map, ← reflectionUnit.naturality, Category.assoc, Functor.id_map,
          ← reflectionHomEquiv_apply, Equiv.apply_symm_apply]
      homEquiv_naturality_right := by
        intro X K T f g
        rw [reflectionHomEquiv_apply, reflectionHomEquiv_apply, Functor.map_comp, Category.assoc] }

/-- The unit on any simplicial set is induced by its actual Kan replacement. -/
@[simp]
theorem kanReflectionAdjunction_unit_app (A : SSet.{u}) :
    kanReflectionAdjunction.unit.app (categoricalEquivalences.Q.obj A) =
      categoricalEquivalences.Q.map (kanReplacementUnit.app A) := by
  rw [← Adjunction.homEquiv_id, kanReflectionAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  refine (reflectionHomEquiv_apply _ _ _).trans (Eq.trans ?_ (reflectionUnit_app A))
  rw [kanHomotopyInclusion.map_id]
  exact Category.comp_id (reflectionUnit.app _)

/-- For a quasicategory, the unit is invertible exactly when the source is Kan. -/
theorem isIso_kanReflectionAdjunction_unit_app_iff (A : SSet.{u}) [A.Quasicategory] :
    IsIso (kanReflectionAdjunction.unit.app (categoricalEquivalences.Q.obj A)) ↔ A.KanComplex := by
  rw [kanReflectionAdjunction_unit_app]
  exact (isIso_map_iff_categoricalEquivalences categoricalEquivalences.Q
    (kanReplacementUnit.app A)).trans (categoricalEquivalences_kanReplacementUnit_iff A)

/-- The reflector is a localization at the morphisms it inverts. -/
theorem kanReflection_isLocalization :
    kanReflection.{u}.IsLocalization
      ((MorphismProperty.isomorphisms _).inverseImage kanReflection) :=
  kanReflectionAdjunction.isLocalization

/-- More concretely, localization at the images of the maps passing every
Kan test already gives the homotopy category of Kan complexes. -/
theorem kanReflection_isLocalization_map :
    kanReflection.{u}.IsLocalization
      (((MorphismProperty.isomorphisms _).inverseImage toKanHomotopyCategory).map
        categoricalEquivalences.Q) := by
  let W := (MorphismProperty.isomorphisms _).inverseImage toKanHomotopyCategory.{u}
  have : (categoricalEquivalences.Q ⋙ kanReflection).IsLocalization W := by
    rw [categoricalLocalization_comp_kanReflection]
    exact toKanHomotopyCategory_isLocalization_of_le W
      (fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi) (fun _ _ _ h ↦ h)
  exact CategoryTheory.Functor.IsLocalization.of_comp categoricalEquivalences.Q kanReflection
    categoricalEquivalences _ W
    (fun _ _ _ hf ↦ isIso_toKanHomotopyCategory_map_of_categoricalEquivalences hf) rfl

end
end LeanFormalizations.Quasicategories
