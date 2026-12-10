module

public import LeanFormalizations.Quasicategories.FilteredDiagrams
public import LeanFormalizations.Quasicategories.JoinExtensions

import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import LeanFormalizations.Quasicategories.UndercategoryLeftFibration

/-!
# Filteredness and vertices of undercategories

The first assertion of HTT Remark 5.3.1.11 expresses filteredness by the
nonemptiness of the undercategory of each small diagram. Its vertices are
the extensions across the diagram's right cone. HTT Lemma 5.3.1.21
gives filteredness of the entire undercategory of a small diagram.
-/

public section

open CategoryTheory
open scoped Simplicial CategoryTheory.Prod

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

/-- A `κ`-small diagram in the undercategory of a `κ`-small diagram
admits a right cone when the ambient quasicategory is `κ`-filtered.
This is the extension assertion of HTT Lemma 5.3.1.21. -/
theorem IsKappaFiltered.extend_in_joinExtensions {C K D : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaFiltered C κ) (hK : IsKappaSmall K κ) (p : K ⟶ C)
    (hD : IsKappaSmall D κ) (f : D ⟶ joinExtensions p) :
    ∃ g : simplicialJoin D (Δ[0] : SSet.{u}) ⟶ joinExtensions p,
      simplicialJoinInl D Δ[0] ≫ g = f := by
  let L := simplicialJoinUnderLeft K
  let adj := simplicialJoinUnderLeftAdjunction K
  let base := Under.mk p
  let q := (adj.homEquiv D base).symm f
  have hq : simplicialJoinInl K D ≫ q.right = p := Under.w q
  obtain ⟨w, hw⟩ := hC.extend (IsKappaSmall.join hC.isRegular.aleph0_le hK hD) q.right
  let e := simplicialJoinAssociator K D (Δ[0] : SSet.{u})
  let v := e.inv ≫ w
  let i := simplicialJoinInl D (Δ[0] : SSet.{u})
  have hi : simplicialJoinBifunctor.map (𝟙 K ×ₘ i) ≫ v = q.right := by
    rw [← simplicialJoinInl_comp_associator]
    simpa only [e, v, Category.assoc, Iso.hom_inv_id_assoc] using hw
  have hinc : simplicialJoinInl K D ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ i) =
      simplicialJoinInl K (simplicialJoin D Δ[0]) := by
    simpa only [Category.id_comp] using simplicialJoinInl_naturality (𝟙 K) i
  have hv : simplicialJoinInl K (simplicialJoin D Δ[0]) ≫ v = p := by
    calc
      _ = (simplicialJoinInl K D ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ i)) ≫ v :=
        congrArg (fun g ↦ g ≫ v) hinc.symm
      _ = p := by rw [Category.assoc, hi, hq]
  let t : L.obj (simplicialJoin D Δ[0]) ⟶ base := Under.homMk v hv
  have ht : L.map i ≫ t = q := Under.UnderMorphism.ext hi
  refine ⟨adj.homEquiv (simplicialJoin D Δ[0]) base t, ?_⟩
  change i ≫ adj.homEquiv (simplicialJoin D Δ[0]) base t = f
  rw [← adj.homEquiv_naturality_left, ht]
  exact (adj.homEquiv D base).apply_symm_apply f

/-- The undercategory of a `κ`-small diagram in a `κ`-filtered quasicategory
is `κ`-filtered (HTT Lemma 5.3.1.21). -/
theorem IsKappaFiltered.joinExtensions {C K : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaFiltered C κ) (hK : IsKappaSmall K κ) (p : K ⟶ C) :
    IsKappaFiltered (joinExtensions p) κ := by
  let _ := hC.quasicategory
  exact ⟨quasicategory_joinExtensions p, hC.isRegular, fun hD f ↦
    hC.extend_in_joinExtensions hK p hD f⟩

/-- A point undercategory of a `κ`-filtered quasicategory is `κ`-filtered.
This is HTT Lemma 5.3.1.21 for a diagram indexed by a single vertex. -/
theorem IsKappaFiltered.joinExtensions_point {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaFiltered C κ) (p : (Δ[0] : SSet.{u}) ⟶ C) :
    IsKappaFiltered (LeanFormalizations.Quasicategories.joinExtensions p) κ := by
  have hpoint : IsKappaSmall (Δ[0] : SSet.{u}) Cardinal.aleph0.{v} :=
    (isKappaSmall_aleph0_iff _).2 inferInstance
  exact hC.joinExtensions (hpoint.of_le hC.isRegular.aleph0_le) p

-- The diagram given by the identity of the walking arrow has a cocone.
example : Nonempty ((joinExtensions (𝟙 (Δ[1] : SSet.{u}))) _⦋0⦌) := by
  have h : IsKappaFiltered (Δ[1] : SSet.{u}) Cardinal.aleph0.{v} :=
    isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0
  have : SSet.Quasicategory (Δ[1] : SSet.{u}) := h.quasicategory
  exact (isKappaFiltered_iff_nonempty_joinExtensions _ h.isRegular).1 h _
    ((isKappaSmall_aleph0_iff _).2 inferInstance) (𝟙 _)

end LeanFormalizations.Quasicategories
