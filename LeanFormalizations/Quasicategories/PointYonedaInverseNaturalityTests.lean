import LeanFormalizations.Quasicategories.PointYonedaInverseNaturality
import LeanFormalizations.Quasicategories.SectionSpaceFunctorOver

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

-- Even for identity coefficients, allow two independent choices of the inverse.
example {X C : SSet.{u}} [C.Quasicategory] (p : X ⟶ C) (hp : leftFibrations p) (y : C _⦋0⦌)
    (s t : pullback p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      sectionSpace p (joinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)))
    (hs : s ≫ pointUndercategorySectionEvaluation p y = 𝟙 _)
    (ht : t ≫ pointUndercategorySectionEvaluation p y = 𝟙 _) :
    let v := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
    let A := pullback p v
    ∃ H : A ⊗ SSet.coherentIso.{u} ⟶ sectionSpace p (joinExtensionsProjection v),
      lift (𝟙 A) (SSet.const SSet.coherentIso.x₀) ≫ H = t ∧
      lift (𝟙 A) (SSet.const SSet.coherentIso.x₁) ≫ H = s ∧
      H ≫ pointUndercategorySectionEvaluation p y = fst A SSet.coherentIso := by
  simpa only [vertexFiberMap_id, sectionSpacePostcompose_id, Category.id_comp, Category.comp_id]
    using exists_pointUndercategoryYonedaInverse_naturality p p hp (𝟙 X) (Category.id_comp p)
      y s t hs ht

#print axioms exists_pointUndercategoryYonedaInverse
#print axioms exists_pointUndercategoryYonedaInverse_naturality

end LeanFormalizations.Quasicategories
