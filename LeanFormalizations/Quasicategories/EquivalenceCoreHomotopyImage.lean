module

public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
public import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
public import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
public import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity

/-!
# The image of the equivalence core on fundamental categories

The actual inclusion is bijective on objects, and on morphisms its image
consists exactly of the isomorphisms between those objects.
-/

public section

open CategoryTheory Opposite LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace SSet

/-- The core inclusion induces a bijection on the actual objects of the
fundamental categories. Every vertex comes from the Kan point. -/
theorem bijective_obj_mapHomotopyCategory_equivalenceCore_ι (X : SSet.{u}) :
    Function.Bijective (mapHomotopyCategory (equivalenceCore X).ι).obj := by
  constructor
  · intro x y h
    apply HomotopyCategory.objEquiv.injective
    apply Subtype.ext
    exact congrArg (fun z ↦ HomotopyCategory.objEquiv z) h
  · intro x
    let v := HomotopyCategory.objEquiv x
    let point : (Δ[0] : SSet.{u}) ⟶ X := yonedaEquiv.symm v
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have hv : v ∈ (equivalenceCore X).obj (op ⦋0⦌) := by
      apply range_le_equivalenceCore_of_kanComplex point
      exact ⟨yonedaEquiv (𝟙 (Δ[0] : SSet.{u})), yonedaEquiv_symm_app_id v⟩
    exact ⟨HomotopyCategory.mk ⟨v, hv⟩, HomotopyCategory.objEquiv.symm_apply_apply x⟩

/-- An ambient morphism between the images of two specified core objects
is invertible exactly when it comes from a morphism with those core endpoints. -/
theorem isIso_iff_exists_mapHomotopyCategory_equivalenceCore_ι (X : SSet.{u}) [X.Quasicategory]
    {x y : (equivalenceCore X : SSet.{u}).HomotopyCategory}
    (f : (mapHomotopyCategory (equivalenceCore X).ι).obj x ⟶
      (mapHomotopyCategory (equivalenceCore X).ι).obj y) :
    IsIso f ↔ ∃ g : x ⟶ y, (mapHomotopyCategory (equivalenceCore X).ι).map g = f := by
  let K := (equivalenceCore X : SSet.{u})
  let i : K ⟶ X := (equivalenceCore X).ι
  constructor
  · intro hf
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom f
    have hm : e.edge ∈ (equivalenceCore X).obj (op ⦋1⦌) :=
      (edge_mem_equivalenceCore_iff_isIso_homMk e).mpr (he.symm ▸ hf)
    let g : K.Edge (HomotopyCategory.objEquiv x) (HomotopyCategory.objEquiv y) :=
      e.toSubcomplex (equivalenceCore X) hm
    have hg : g.map i = e := Edge.ext rfl
    exact ⟨HomotopyCategory.homMk g, (mapHomotopyCategory_map_homMk i g).trans
      ((congrArg HomotopyCategory.homMk hg).trans he)⟩
  · rintro ⟨g, rfl⟩
    have : IsGroupoid K.HomotopyCategory :=
      ((kanComplex_iff_quasicategory_and_isGroupoid K).mp (kanComplex_equivalenceCore X)).2
    let : IsIso g := IsGroupoid.all_isIso g
    infer_instance

end SSet
