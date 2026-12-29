module

public import LeanFormalizations.Quasicategories.CylinderMappingFiber
public import LeanFormalizations.Quasicategories.FiniteSpinePath

/-!
# Families on a spine with specified vertices

Maps out of a finite spine with a simplicial parameter and prescribed constant
vertices are determined by the corresponding families of consecutive edges.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.SimplexCoordinate

/-- An actual parametrized map on the spine whose original vertex
restrictions are the prescribed constant maps. -/
abbrev FixedVertexSpineFamily {X : SSet.{u}} {n : ℕ}
    (a : Fin (n + 2) → X _⦋0⦌) (T : SSet.{u}) :=
  { f : (spineSubcomplex (n + 1) : SSet.{u}) ⊗ T ⟶ X //
    ∀ j, SSet.yonedaEquiv.symm ((spinePath (n + 1)).vertex j) ▷ T ≫ f =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) T ≫ SSet.const (a j) }

private def transpose {A T X : SSet.{u}} : (A ⊗ T ⟶ X) ≃
    (A ⟶ (ihom T).obj X) where
  toFun f := curry ((β_ T A).hom ≫ f)
  invFun f := (β_ T A).inv ≫ uncurry f
  left_inv f := by simp only [uncurry_curry, Iso.inv_hom_id_assoc]
  right_inv f := by simp only [Iso.hom_inv_id_assoc, curry_uncurry]

private theorem transpose_pre {A B T X : SSet.{u}} (d : A ⟶ B) (f : B ⊗ T ⟶ X) :
    transpose (d ▷ T ≫ f) = d ≫ transpose f := by
  change curry ((β_ T A).hom ≫ d ▷ T ≫ f) = d ≫ curry ((β_ T B).hom ≫ f)
  rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc]

private theorem delta_one_whisker (T : SSet.{u}) :
    (stdSimplex.δ (1 : Fin 2)) ▷ T =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) T ≫ leftCylinderEndpoint 0 T := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const]
  · simp [leftCylinderEndpoint]

private theorem delta_zero_whisker (T : SSet.{u}) :
    (stdSimplex.δ (0 : Fin 2)) ▷ T =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) T ≫ leftCylinderEndpoint 1 T := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]
  · simp [leftCylinderEndpoint]

private theorem epi_vertex_projection (T : SSet.{u}) :
    Epi (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) T) :=
  epi_of_epi_fac (CartesianMonoidalCategory.lift_snd
    (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 T))

private theorem restrict_edge_endpoints {X T : SSet.{u}} {n : ℕ}
    {a : Fin (n + 2) → X _⦋0⦌} (f : FixedVertexSpineFamily a T) (i : Fin (n + 1)) :
    let e := SSet.yonedaEquiv.symm ((spinePath (n + 1)).arrow i)
    (leftCylinderEndpoint 0 T ≫ e ▷ T ≫ f.val = SSet.const (a i.castSucc)) ∧
      (leftCylinderEndpoint 1 T ≫ e ▷ T ≫ f.val = SSet.const (a i.succ)) := by
  let := epi_vertex_projection T
  dsimp only
  constructor
  · apply (cancel_epi (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) T)).1
    rw [← Category.assoc, ← delta_one_whisker, ← comp_whiskerRight_assoc,
      spinePath_arrow_source, f.property]
  · apply (cancel_epi (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) T)).1
    rw [← Category.assoc, ← delta_zero_whisker, ← comp_whiskerRight_assoc,
      spinePath_arrow_target, f.property]

private abbrev FixedEdgeFamily {X : SSet.{u}} {n : ℕ}
    (a : Fin (n + 2) → X _⦋0⦌) (T : SSet.{u}) :=
  ∀ i : Fin (n + 1), { f : (Δ[1] : SSet.{u}) ⊗ T ⟶ X //
    leftCylinderEndpoint 0 T ≫ f = SSet.const (a i.castSucc) ∧
    leftCylinderEndpoint 1 T ≫ f = SSet.const (a i.succ) }

private def restrictFixedEdges {X T : SSet.{u}} {n : ℕ}
    {a : Fin (n + 2) → X _⦋0⦌} (f : FixedVertexSpineFamily a T) : FixedEdgeFamily a T :=
  fun i ↦ ⟨SSet.yonedaEquiv.symm ((spinePath (n + 1)).arrow i) ▷ T ≫ f.val,
    restrict_edge_endpoints f i⟩

private def pathOfFixedEdges {X T : SSet.{u}} {n : ℕ}
    {a : Fin (n + 2) → X _⦋0⦌} (g : FixedEdgeFamily a T) :
    ((ihom T).obj X).Path (n + 1) where
  vertex j := SSet.yonedaEquiv (transpose (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) T ≫
    SSet.const (a j)))
  arrow i := SSet.yonedaEquiv (transpose (g i).val)
  arrow_src i := by
    change ((ihom T).obj X).map (SimplexCategory.δ (1 : Fin 2)).op
      (SSet.yonedaEquiv (transpose (g i).val)) = _
    rw [SSet.yonedaEquiv_naturality, ← transpose_pre]
    change SSet.yonedaEquiv (transpose (stdSimplex.δ (1 : Fin 2) ▷ T ≫ (g i).val)) = _
    rw [delta_one_whisker, Category.assoc, (g i).property.1]
  arrow_tgt i := by
    change ((ihom T).obj X).map (SimplexCategory.δ (0 : Fin 2)).op
      (SSet.yonedaEquiv (transpose (g i).val)) = _
    rw [SSet.yonedaEquiv_naturality, ← transpose_pre]
    change SSet.yonedaEquiv (transpose (stdSimplex.δ (0 : Fin 2) ▷ T ≫ (g i).val)) = _
    rw [delta_zero_whisker, Category.assoc, (g i).property.2]

private noncomputable def glueFixedEdges {X T : SSet.{u}} {n : ℕ}
    {a : Fin (n + 2) → X _⦋0⦌} (g : FixedEdgeFamily a T) : FixedVertexSpineFamily a T := by
  let E := spinePathEquiv n ((ihom T).obj X)
  refine ⟨transpose.symm (E.symm (pathOfFixedEdges g)), fun j ↦ ?_⟩
  apply transpose.injective
  rw [transpose_pre, Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← spinePathEquiv_apply_vertex]
  exact congrArg (fun p ↦ SSet.Path.vertex p j) (E.apply_symm_apply (pathOfFixedEdges g))

private theorem restrictFixedEdges_glueFixedEdges {X T : SSet.{u}} {n : ℕ}
    {a : Fin (n + 2) → X _⦋0⦌} (g : FixedEdgeFamily a T) :
    restrictFixedEdges (glueFixedEdges g) = g := by
  funext i
  apply Subtype.ext
  apply transpose.injective
  change transpose (SSet.yonedaEquiv.symm ((spinePath (n + 1)).arrow i) ▷ T ≫
    transpose.symm ((spinePathEquiv n ((ihom T).obj X)).symm (pathOfFixedEdges g))) =
    transpose (g i).val
  rw [transpose_pre, Equiv.apply_symm_apply, spinePathEquiv_symm_edge]
  exact Equiv.symm_apply_apply SSet.yonedaEquiv (transpose (g i).val)

private theorem restrictFixedEdges_injective {X T : SSet.{u}} {n : ℕ}
    {a : Fin (n + 2) → X _⦋0⦌} :
    Function.Injective (restrictFixedEdges (a := a) (T := T)) := by
  intro f g h
  apply Subtype.ext
  apply transpose.injective
  apply (spinePathEquiv n ((ihom T).obj X)).injective
  apply SSet.Path.ext'
  intro i
  have hi := congrArg (fun z : FixedEdgeFamily a T ↦ (z i).val) h
  change SSet.yonedaEquiv.symm ((spinePath (n + 1)).arrow i) ▷ T ≫ f.val =
    SSet.yonedaEquiv.symm ((spinePath (n + 1)).arrow i) ▷ T ≫ g.val at hi
  simpa only [spinePathEquiv_apply_arrow, ← transpose_pre] using
    congrArg (fun k ↦ SSet.yonedaEquiv (transpose k)) hi

/-- The actual fixed-vertex spine families correspond to the consecutive
families in the existing fixed-endpoint cylinder mapping spaces. -/
noncomputable def fixedVertexSpineFamilyEquiv {X T : SSet.{u}} {n : ℕ}
    (a : Fin (n + 2) → X _⦋0⦌) :
    FixedVertexSpineFamily a T ≃ (∀ i : Fin (n + 1), T ⟶ cylinderMappingFiber (a i.castSucc) (a i.succ)) :=
  (show FixedVertexSpineFamily a T ≃ FixedEdgeFamily a T from
    { toFun := restrictFixedEdges
      invFun := glueFixedEdges
      left_inv := fun f ↦ restrictFixedEdges_injective
        (restrictFixedEdges_glueFixedEdges (restrictFixedEdges f))
      right_inv := restrictFixedEdges_glueFixedEdges }).trans
    (Equiv.piCongrRight fun i ↦ (cylinderMappingFiberHomEquiv (a i.castSucc) (a i.succ)).symm)

/-- The comparison reads each original consecutive edge in the actual
parametrized map. -/
theorem fixedVertexSpineFamilyEquiv_edge {X T : SSet.{u}} {n : ℕ}
    {a : Fin (n + 2) → X _⦋0⦌} (f : FixedVertexSpineFamily a T) (i : Fin (n + 1)) :
    (cylinderMappingFiberHomEquiv (a i.castSucc) (a i.succ)
      (fixedVertexSpineFamilyEquiv a f i)).val =
      SSet.yonedaEquiv.symm ((spinePath (n + 1)).arrow i) ▷ T ≫ f.val := by
  change (cylinderMappingFiberHomEquiv (a i.castSucc) (a i.succ)
    ((cylinderMappingFiberHomEquiv (a i.castSucc) (a i.succ)).symm
      (restrictFixedEdges f i))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Precompose in the parameter, retaining the prescribed vertices. -/
def FixedVertexSpineFamily.precomp {X S T : SSet.{u}} {n : ℕ}
    {a : Fin (n + 2) → X _⦋0⦌} (f : FixedVertexSpineFamily a T) (k : S ⟶ T) :
    FixedVertexSpineFamily a S := by
  refine ⟨(spineSubcomplex (n + 1) : SSet.{u}) ◁ k ≫ f.val, fun j ↦ ?_⟩
  simp only [← whisker_exchange_assoc, f.property, SSet.comp_const]

/-- The family correspondence is natural in the simplicial parameter. -/
theorem fixedVertexSpineFamilyEquiv_precomp {X S T : SSet.{u}} {n : ℕ}
    {a : Fin (n + 2) → X _⦋0⦌} (f : FixedVertexSpineFamily a T) (k : S ⟶ T) :
    fixedVertexSpineFamilyEquiv a (f.precomp k) =
      fun i ↦ k ≫ fixedVertexSpineFamilyEquiv a f i := by
  funext i
  apply (cylinderMappingFiberHomEquiv (a i.castSucc) (a i.succ)).injective
  apply Subtype.ext
  rw [fixedVertexSpineFamilyEquiv_edge, cylinderMappingFiberHomEquiv_naturality,
    fixedVertexSpineFamilyEquiv_edge]
  change SSet.yonedaEquiv.symm ((spinePath (n + 1)).arrow i) ▷ S ≫
      ((spineSubcomplex (n + 1) : SSet.{u}) ◁ k) ≫ f.val =
    (Δ[1] : SSet.{u}) ◁ k ≫ SSet.yonedaEquiv.symm ((spinePath (n + 1)).arrow i) ▷ T ≫ f.val
  rw [whisker_exchange_assoc]

end LeanFormalizations.Quasicategories.SimplexCoordinate
