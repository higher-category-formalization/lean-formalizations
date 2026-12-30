module

public import LeanFormalizations.Quasicategories.PointYonedaNaturality
public import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Changing coefficients in the inverse Yoneda map

For a left fibration over a quasicategory, choose a section of evaluation at the identity.
For a map over the base, the two induced maps from the source fiber to the target section
space agree up to a coherent homotopy whose evaluation stays fixed.

This models the family square of Rzk sHoTT, `09-yoneda.rzk.md`, Lemma 9.2(ii).
Here the inverse is any strict section. Identifying a specific interpretation of
covariant transport with such a section is a separate comparison.
-/

public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {X X' C : SSet.{u}} [C.Quasicategory]

/-- A strict section of evaluation and the other inverse law over the vertex fiber. -/
theorem exists_pointUndercategoryYonedaInverse (p : X ⟶ C) (hp : leftFibrations p)
    (y : C _⦋0⦌) :
    let E := pointUndercategorySectionEvaluation p y
    let S := sectionSpace p (joinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))
    ∃ (s : pullback p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) ⟶ S)
      (H : S ⊗ SSet.coherentIso.{u} ⟶ S),
      s ≫ E = 𝟙 _ ∧
      lift (𝟙 S) (SSet.const SSet.coherentIso.x₀) ≫ H = E ≫ s ∧
      lift (𝟙 S) (SSet.const SSet.coherentIso.x₁) ≫ H = 𝟙 S ∧
      H ≫ E = fst S SSet.coherentIso ≫ E :=
  SSet.exists_coherentSection_of_rlp_monomorphisms
    (rlp_monomorphisms_pointUndercategorySectionEvaluation p hp y)

/-- For any strict sections, changing coefficients before or after the inverse gives
coherently homotopic families. The entire homotopy evaluates to the given fiber map.
Only the target needs the lifting property once the source section is supplied. -/
theorem exists_pointUndercategoryYonedaInverse_naturality (p : X ⟶ C) (q : X' ⟶ C)
    (hq : leftFibrations q) (f : X ⟶ X') (hf : f ≫ q = p) (y : C _⦋0⦌)
    (s : pullback p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      sectionSpace p (joinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)))
    (t : pullback q (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      sectionSpace q (joinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)))
    (hs : s ≫ pointUndercategorySectionEvaluation p y = 𝟙 _)
    (ht : t ≫ pointUndercategorySectionEvaluation q y = 𝟙 _) :
    let v := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
    let A := pullback p v
    let b := vertexFiberMap p q f hf v
    ∃ H : A ⊗ SSet.coherentIso.{u} ⟶ sectionSpace q (joinExtensionsProjection v),
      lift (𝟙 A) (SSet.const SSet.coherentIso.x₀) ≫ H = b ≫ t ∧
      lift (𝟙 A) (SSet.const SSet.coherentIso.x₁) ≫ H =
        s ≫ sectionSpacePostcompose p q f hf (joinExtensionsProjection v) ∧
      H ≫ pointUndercategorySectionEvaluation q y = fst A SSet.coherentIso ≫ b := by
  dsimp only
  apply SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
    (rlp_monomorphisms_pointUndercategorySectionEvaluation q hq y)
  · rw [Category.assoc, ht, Category.comp_id]
  · rw [Category.assoc, sectionSpacePostcompose_pointUndercategorySectionEvaluation,
      ← Category.assoc, hs, Category.id_comp]

end LeanFormalizations.Quasicategories
