module

import LeanFormalizations.CompleteSegalSpaces.CovariantRepresentableEdges

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev zero : I _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev one : I _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)
private abbrev constantZero : I ⟶ I := SSet.const zero

-- Lists of vertices in each vertical degree, with genuine horizontal face maps.
private def vertexPowers (n : ℕ) : SSet.{0} where
  obj d := Fin (n + 1) → I.obj d
  map f := ↾fun xs i => I.map f (xs i)
  map_id d := by
    ext xs i
    exact ConcreteCategory.congr_hom (I.map_id d) (xs i)
  map_comp f g := by
    ext xs i
    exact ConcreteCategory.congr_hom (I.map_comp f g) (xs i)

private def X : BisimplicialSet.{0} where
  obj n := vertexPowers n.unop.len
  map f := { app _ := ↾fun xs i => xs (f.unop.toOrderHom i)
             naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private def a : Vertex X := fun _ => zero

private def movingTarget : I ⟶ X.obj (op ⦋0⦌) where
  app _ := ↾fun t _ => t
  naturality _ _ _ := rfl

private def firstCoordinate : X.obj (op ⦋0⦌) ⟶ I where
  app _ := ↾fun t => t 0
  naturality _ _ _ := rfl

private def sampleEdge : I ⟶ X.obj (op ⦋1⦌) where
  app d := ↾fun t i => Fin.cases (constantZero.app d t) (fun _ => t) i
  naturality _ _ f := by
    ext t
    funext i
    fin_cases i
    · exact constantZero.naturality_apply f t
    · rfl

private theorem sampleEdge_source :
    sampleEdge ≫ X.map (SimplexCategory.δ (1 : Fin 2)).op =
      SSet.stdSimplex.isTerminalObj₀.from I ≫ SSet.const a := by
  ext d t
  funext i
  fin_cases i
  rfl

private theorem sampleEdge_target :
    sampleEdge ≫ X.map (SimplexCategory.δ (0 : Fin 2)).op = movingTarget := by
  ext d t
  funext i
  fin_cases i
  rfl

private def orderedEdge :
    {f : I ⟶ X.obj (op ⦋1⦌) //
      f ≫ X.map (SimplexCategory.δ (1 : Fin 2)).op =
        SSet.stdSimplex.isTerminalObj₀.from I ≫ SSet.const a ∧
      f ≫ X.map (SimplexCategory.δ (0 : Fin 2)).op = movingTarget} :=
  ⟨sampleEdge, sampleEdge_source, sampleEdge_target⟩

-- The inverse represents this moving target by the specified edge family.
example : ((covariantRepresentableEdgeFamilyEquiv X a movingTarget).symm orderedEdge).val ≫
    covariantRepresentableEdgeMap X a = sampleEdge := by
  have h := congrArg Subtype.val
    ((covariantRepresentableEdgeFamilyEquiv X a movingTarget).apply_symm_apply orderedEdge)
  rw [covariantRepresentableEdgeFamilyEquiv_apply_val] at h
  exact h

-- The target at vertex 1 differs from the fixed source at vertex 0.
example : sampleEdge ≫ X.map (SimplexCategory.δ (0 : Fin 2)).op ≠
    SSet.stdSimplex.isTerminalObj₀.from I ≫ SSet.const a := by
  intro h
  rw [sampleEdge_target] at h
  have g : 𝟙 I = constantZero := congrArg (· ≫ firstCoordinate) h
  have w := congrArg SSet.yonedaEquiv (congrArg ((SSet.const one : Δ[0] ⟶ I) ≫ ·) g)
  rw [Category.comp_id, SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at w
  exact Fin.zero_ne_one (SSet.stdSimplex.obj₀Equiv.symm.injective w.symm)

example : verticalPoint (covariantRepresentableIdentityMap X a) ≫
    covariantRepresentableEdgeMap X a =
      SSet.const a ≫ X.map (SimplexCategory.σ (0 : Fin 1)).op :=
  covariantRepresentableEdgeMap_identity X a
