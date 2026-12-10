module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

/-!
# Vertices of inner anodyne extensions

An inner horn in dimension at least two contains every vertex of its simplex.
Evaluation at degree zero preserves the coproducts, pushouts and colimits used
to generate inner anodyne extensions, so those extensions are bijective on
vertices. This is a prerequisite for the comparison with categorical
equivalences in Cisinski's *Higher Categories and Homotopical Algebra*, Ch. 3.
For the definition of inner anodyne extension, see Kerodon, Tag 01BR.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite
open scoped Simplicial

universe u

namespace SSet

/-- An inner anodyne extension induces a bijection on vertices. -/
theorem innerAnodyneExtensions.bijective_app_zero {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : innerAnodyneExtensions f) : Function.Bijective (f.app (op ⦋0⦌)) := by
  let vertices : SSet.{u} ⥤ Type u := SSet.evaluation.obj (op ⦋0⦌)
  let vertexIsos := (isomorphisms (Type u)).inverseImage vertices
  have horns : innerHornInclusions ≤ vertexIsos := by
    rintro _ _ _ ⟨i, _, _⟩
    apply (isIso_iff_bijective _).2
    exact ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, by simp⟩, rfl⟩⟩
  have : vertexIsos.IsStableUnderCoproducts.{u} := {
    isStableUnderCoproductsOfShape _ :=
      ⟨fun F G c d hc hd α hα φ hφ ↦ by
        change IsIso (vertices.map φ)
        exact IsStableUnderColimitsOfShape.condition (W := isomorphisms (Type u))
          (F ⋙ vertices) (G ⋙ vertices) (vertices.mapCocone c) (vertices.mapCocone d)
          (isColimitOfPreserves vertices hc) (isColimitOfPreserves vertices hd)
          (Functor.whiskerRight α vertices) hα (vertices.map φ) (fun j ↦ by
            change vertices.map (c.ι.app j) ≫ vertices.map φ =
              vertices.map (α.app j) ≫ vertices.map (d.ι.app j)
            rw [← Functor.map_comp, ← Functor.map_comp, hφ j])⟩ }
  have : vertexIsos.IsStableUnderCobaseChange := {
    of_isPushout sq h := by
      change IsIso (vertices.map _) at h ⊢
      let := h
      exact (Functor.map_isPushout vertices sq).isIso_inl_of_isIso }
  have cells : (coproducts.{u} innerHornInclusions).pushouts ≤ vertexIsos :=
    pushouts_le_iff.mpr (coproducts_le_iff.mpr horns)
  rw [innerAnodyneExtensions_eq_retracts_transfiniteCompositionsOfShape] at hf
  obtain ⟨_, _, g, retract, sequence⟩ := hf
  have sequence' : vertexIsos.transfiniteCompositionsOfShape ℕ g :=
    transfiniteCompositionsOfShape_monotone ℕ cells _ sequence
  have hg : IsIso (vertices.map g) :=
    (isomorphisms (Type u)).transfiniteCompositionsOfShape_le ℕ _
      (transfiniteCompositionsOfShape_map_of_preserves ℕ vertices g sequence')
  exact (isIso_iff_bijective _).1
    (MorphismProperty.of_retract (P := isomorphisms (Type u)) (retract.map vertices) hg)

-- The middle 2-horn has all vertices, and its top-dimensional simplex is missing.
example : Function.Bijective ((horn.{u} 2 1).ι.app (op ⦋0⦌)) ∧
    ¬ Function.Surjective ((horn.{u} 2 1).ι.app (op ⦋2⦌)) := by
  refine ⟨(innerAnodyneExtensions.horn_ι (n := 2) (i := 1)
    (by decide) (by decide)).bijective_app_zero, ?_⟩
  intro surj
  obtain ⟨⟨s, hs⟩, he⟩ := surj (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  change s = stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) at he
  subst s
  obtain ⟨j, _, hj⟩ := (mem_horn_iff_notMem_range _ _).mp hs
  exact hj ⟨j, rfl⟩

-- The inclusion of vertex 0 misses vertex 1, so it cannot be inner anodyne.
example : ¬ innerAnodyneExtensions (stdSimplex.{u}.δ (1 : Fin 2)) := by
  intro h
  obtain ⟨x, hx⟩ := h.bijective_app_zero.2 (stdSimplex.obj₀Equiv.symm 1)
  rw [stdSimplex.δ_one_eq_const] at hx
  have he := congrArg (stdSimplex.obj₀Equiv (n := 1)) hx
  change (0 : Fin 2) = 1 at he
  exact (by decide : (0 : Fin 2) ≠ 1) he

end SSet
