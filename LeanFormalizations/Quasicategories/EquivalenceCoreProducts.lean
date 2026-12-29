module

public import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
public import LeanFormalizations.Quasicategories.KanProductComparison

/-!
# Products of equivalence cores

The core of a product of quasicategories is the product of the individual
cores. The core inclusion corresponds to the actual product of the core
inclusions. This gives the product-of-cores clause of Cisinski 3.5.7.
-/

public section

open CategoryTheory Limits SSet

universe u

namespace LeanFormalizations.Quasicategories

/-- The actual core of a small product of quasicategories is the product of their cores. -/
noncomputable def equivalenceCorePiIso {I : Type u} (X : I → SSet.{u})
    (hX : ∀ i, (X i).Quasicategory) :
    (equivalenceCore (∏ᶜ X) : SSet.{u}) ≅ ∏ᶜ (fun i ↦ (equivalenceCore (X i) : SSet.{u})) := by
  let C (i : I) : SSet.{u} := equivalenceCore (X i)
  let : (∏ᶜ C).KanComplex :=
    kanComplex_of_limit_fan (productIsProduct C) (fun i ↦ @kanComplex_equivalenceCore (X i) (hX i))
  let inclusion : ∏ᶜ C ⟶ ∏ᶜ X := Limits.Pi.map (fun i ↦ (equivalenceCore (X i)).ι)
  let lift : ∏ᶜ C ⟶ (equivalenceCore (∏ᶜ X) : SSet.{u}) :=
    Subcomplex.lift inclusion (range_le_equivalenceCore_of_kanComplex inclusion)
  have lift_ι : lift ≫ (equivalenceCore (∏ᶜ X)).ι = inclusion :=
    Subcomplex.lift_ι _ _
  have lift_π (i : I) : lift ≫ equivalenceCoreMap (Limits.Pi.π X i) = Limits.Pi.π C i := by
    apply (cancel_mono (equivalenceCore (X i)).ι).1
    rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc, lift_ι, Limits.Pi.map_π]
  refine
    { hom := Limits.Pi.lift (fun i ↦ equivalenceCoreMap (Limits.Pi.π X i))
      inv := lift
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_mono (equivalenceCore (∏ᶜ X)).ι).1
    rw [Category.assoc, lift_ι, Category.id_comp]
    apply Limits.Pi.hom_ext
    intro i
    rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, Limits.Pi.lift_comp_π,
      equivalenceCoreMap_ι]
  · apply Limits.Pi.hom_ext
    intro i
    rw [Category.assoc, Limits.Pi.lift_comp_π, lift_π, Category.id_comp]

/-- Each projection of the core product comparison is the actual restriction of the
corresponding ambient projection. -/
@[reassoc (attr := simp)]
theorem equivalenceCorePiIso_hom_π {I : Type u} (X : I → SSet.{u})
    (hX : ∀ i, (X i).Quasicategory) (i : I) :
    (equivalenceCorePiIso X hX).hom ≫ Limits.Pi.π (fun j ↦ (equivalenceCore (X j) : SSet.{u})) i =
      equivalenceCoreMap (Limits.Pi.π X i) :=
  Limits.Pi.lift_comp_π _ _

/-- The inverse comparison over the ambient product is the actual product of the
core inclusions. -/
@[reassoc (attr := simp)]
theorem equivalenceCorePiIso_inv_ι {I : Type u} (X : I → SSet.{u})
    (hX : ∀ i, (X i).Quasicategory) :
    (equivalenceCorePiIso X hX).inv ≫ (equivalenceCore (∏ᶜ X)).ι =
      Limits.Pi.map (fun i ↦ (equivalenceCore (X i)).ι) := by
  unfold equivalenceCorePiIso
  rfl

/-- The product of the core inclusions has simplicial range equal to the literal
equivalence core subcomplex of the ambient product. -/
theorem range_piMap_equivalenceCore_ι {I : Type u} (X : I → SSet.{u})
    (hX : ∀ i, (X i).Quasicategory) :
    Subcomplex.range (Limits.Pi.map (fun i ↦ (equivalenceCore (X i)).ι)) = equivalenceCore (∏ᶜ X) := by
  rw [← equivalenceCorePiIso_inv_ι X hX, Subcomplex.range_comp, Subcomplex.range_eq_top,
    Subcomplex.image_top]
  exact Subfunctor.range_ι _

end LeanFormalizations.Quasicategories
