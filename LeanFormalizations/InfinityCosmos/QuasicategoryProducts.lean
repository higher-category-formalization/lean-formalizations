module

public import LeanFormalizations.Quasicategories.Isofibrations
public import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape

import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Small products of quasicategories

A horn in a product is filled by choosing one filler in each coordinate.
Consequently the full subcategory of quasicategories inherits products from
simplicial sets, as used in Riehl–Verity, *Elements of ∞-Category Theory*,
Definition 1.2.1(i) and Proposition 1.2.10. Products of coherent isofibrations
are coherent isofibrations by the same componentwise lifting argument.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open scoped Simplicial

universe u v

namespace SSet

/-- Any discrete limit of quasicategories in simplicial sets is a quasicategory. -/
instance quasicategory_closedUnderProducts (J : Type v) :
    ObjectProperty.IsClosedUnderLimitsOfShape (Quasicategory : ObjectProperty SSet.{u})
      (Discrete J) where
  limitsOfShape_le := by
    rintro X ⟨P⟩
    constructor
    intro n i f h₀ h₁
    have fills (j : Discrete J) :
        ∃ g : Δ[n + 2] ⟶ P.diag.obj j, f ≫ P.π.app j = (horn (n + 2) i).ι ≫ g :=
      (P.prop_diag_obj j).hornFilling' (f ≫ P.π.app j) h₀ h₁
    choose g hg using fills
    let c := Cone.mk (Δ[n + 2] : SSet.{u}) (Discrete.natTrans g)
    refine ⟨P.isLimit.lift c, P.isLimit.hom_ext (fun j ↦ ?_)⟩
    rw [Category.assoc, P.isLimit.fac]
    exact hg j

/-- Products of maps satisfying inner-horn and coherent-source lifting satisfy
both lifting properties. -/
instance quasicategoryIsofibrations_stableUnderProducts (J : Type v) :
    quasicategoryIsofibrations.{u}.IsStableUnderProductsOfShape J := by
  apply IsStableUnderProductsOfShape.mk
  intro A B _ _ f hf
  have lifts (j : J) := (quasicategoryIsofibrations_iff (f j)).1 (hf j)
  refine (quasicategoryIsofibrations_iff _).2 ⟨?_, ?_⟩
  · rw [innerFibration_iff]
    intro X Y i hi
    let : ∀ j, HasLiftingProperty i (f j) := fun j ↦
      (innerFibration_iff (f j)).1 (lifts j).1 i hi
    infer_instance
  · let : ∀ j, HasLiftingProperty coherentIso.sourceInclusion (f j) :=
      fun j ↦ (lifts j).2
    infer_instance

-- The inclusion creates small products, so the walking arrow admits its product
-- with itself in the full subcategory.
example : HasTerminal SSet.QCat.{u} := inferInstance

noncomputable example : CreatesLimitsOfShape (Discrete (Fin 2)) (ObjectProperty.ι (Quasicategory : ObjectProperty SSet.{0})) :=
  inferInstance

example : HasProduct (fun _ : Fin 2 ↦ (⟨nerve (Fin 2), inferInstance⟩ : SSet.QCat.{0})) :=
  inferInstance

end SSet
