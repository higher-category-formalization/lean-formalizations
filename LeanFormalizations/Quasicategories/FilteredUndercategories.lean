module

public import LeanFormalizations.Quasicategories.FilteredDiagrams
public import LeanFormalizations.Quasicategories.JoinExtensions

/-!
# Filteredness and vertices of undercategories

The first assertion of HTT Remark 5.3.1.11 expresses filteredness by the
nonemptiness of the undercategory of each small diagram. Its vertices are
the extensions across the diagram's right cone.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

/-- The undercategory of a diagram has a vertex exactly when the diagram
extends across its right cone. -/
theorem nonempty_joinExtensions_vertices_iff {K X : SSet.{u}} (f : K ⟶ X) :
    Nonempty ((joinExtensions f) _⦋0⦌) ↔
      ∃ g : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X,
        simplicialJoinInl K Δ[0] ≫ g = f := by
  let e := joinExtensionsSimplexEquiv f ⦋0⦌
  constructor
  · rintro ⟨x⟩
    exact ⟨(e x).val, (e x).property⟩
  · rintro ⟨g, hg⟩
    exact ⟨e.symm ⟨g, hg⟩⟩

/-- A quasicategory is `κ`-filtered exactly when every `κ`-small diagram
has a vertex in its undercategory, as in HTT Remark 5.3.1.11. -/
theorem isKappaFiltered_iff_nonempty_joinExtensions (C : SSet.{u}) [SSet.Quasicategory C]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered C κ ↔ ∀ (K : SSet.{u}), IsKappaSmall K κ →
      ∀ f : K ⟶ C, Nonempty ((joinExtensions f) _⦋0⦌) := by
  constructor
  · intro h K hK f
    exact (nonempty_joinExtensions_vertices_iff f).2 (h.extend hK f)
  · intro h
    exact ⟨inferInstance, hκ, fun {K} hK f ↦
      (nonempty_joinExtensions_vertices_iff f).1 (h K hK f)⟩

-- The diagram given by the identity of the walking arrow has a cocone.
example : Nonempty ((joinExtensions (𝟙 (Δ[1] : SSet.{u}))) _⦋0⦌) := by
  have h : IsKappaFiltered (Δ[1] : SSet.{u}) Cardinal.aleph0.{v} :=
    isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0
  have : SSet.Quasicategory (Δ[1] : SSet.{u}) := h.quasicategory
  exact (isKappaFiltered_iff_nonempty_joinExtensions _ h.isRegular).1 h _
    ((isKappaSmall_aleph0_iff _).2 inferInstance) (𝟙 _)

end LeanFormalizations.Quasicategories
