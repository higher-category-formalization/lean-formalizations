module

public import LeanFormalizations.Quasicategories.VertexConstantFirstOuterHorn
public import LeanFormalizations.Quasicategories.CylinderMappingFiber
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Left-inverse triangle for a vertex-constant homotopy

The actual first outer horn is the pushout of the given edge and
the constant edge at its source. If the given homotopy has a constant
value at each vertex, its extension to the triangle has those same
values. This provides the left-inverse triangle used in comparing
the standard fat point join with the ordinary join.

See HTT Proposition 4.2.1.2, Riehl–Verity Proposition D.4.6 and
Corollary D.4.16.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet
open CartesianMonoidalCategory (fst snd)

noncomputable section

private theorem source_face_whiskerRight (P : SSet.{u}) :
    stdSimplex.δ (1 : Fin 2) ▷ P =
      snd (Δ[0] : SSet.{u}) P ≫ leftCylinderEndpoint 0 P := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const]
  · simp [leftCylinderEndpoint]

/-- A vertex-constant edge in the actual function simplicial set has a
left inverse triangle whose restriction to each vertex is still constant. -/
theorem exists_leftInverseTriangle_of_vertex_constant_homotopy {P X : SSet.{u}} [X.Quasicategory]
    (e : ((Δ[1] : SSet.{u}) ⊗ P) ⟶ X) (v : P ⟶ X)
    (hV : ∀ a : P _⦋0⦌,
      ((Δ[1] : SSet.{u}) ◁ (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P)) ≫ e =
        snd (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.const a ≫ v) :
    ∃ m : ((Δ[2] : SSet.{u}) ⊗ P) ⟶ X,
      (stdSimplex.δ (2 : Fin 3) ▷ P) ≫ m = e ∧
      (stdSimplex.δ (1 : Fin 3) ▷ P) ≫ m =
        snd (Δ[1] : SSet.{u}) P ≫ leftCylinderEndpoint 0 P ≫ e ∧
      ∀ a : P _⦋0⦌,
        ((Δ[2] : SSet.{u}) ◁ (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P)) ≫ m =
          snd (Δ[2] : SSet.{u}) Δ[0] ≫ SSet.const a ≫ v := by
  let H := horn.{u} 2 0
  let src := leftCylinderEndpoint 0 P ≫ e
  let s := snd (Δ[1] : SSet.{u}) P ≫ src
  let face := stdSimplex.δ.{u} (1 : Fin 2)
  let PO (B : SSet.{u}) := (tensorRight B).map_isPushout horn₂₀.isPushout
  have comm : (face ▷ P) ≫ e = (face ▷ P) ≫ s := by
    dsimp only [s, face, src]
    rw [CartesianMonoidalCategory.whiskerRight_snd_assoc, source_face_whiskerRight, Category.assoc]
  let f := (PO P).desc e s comm
  have he : (horn₂₀.ι₀₁ ▷ P) ≫ f = e := (PO P).inl_desc _ _ _
  have hs : (horn₂₀.ι₀₂ ▷ P) ≫ f = s := (PO P).inr_desc _ _ _
  have sourceVertex (a : P _⦋0⦌) :
      (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P) ≫ src = SSet.const a ≫ v := by
    let c : (Δ[0] : SSet.{u}) ⟶ P := SSet.const a
    let endpoint := leftCylinderEndpoint 0 (Δ[0] : SSet.{u})
    have natural : endpoint ≫ ((Δ[1] : SSet.{u}) ◁ c) = c ≫ leftCylinderEndpoint 0 P := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [endpoint, leftCylinderEndpoint]
    have eq := congrArg (endpoint ≫ ·) (hV a)
    rw [← Category.assoc, natural, Category.assoc] at eq
    have hSnd : endpoint ≫ snd (Δ[1] : SSet.{u}) Δ[0] = 𝟙 _ := by
      simp [endpoint, leftCylinderEndpoint]
    rw [reassoc_of% hSnd] at eq
    exact eq
  have allVertices (a : P _⦋0⦌) :
      ((H : SSet.{u}) ◁ (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P)) ≫ f =
        snd (H : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.const a ≫ v := by
    let c : (Δ[0] : SSet.{u}) ⟶ P := SSet.const a
    apply (PO (Δ[0] : SSet.{u})).hom_ext
    · change (horn₂₀.ι₀₁ ▷ (Δ[0] : SSet.{u})) ≫ ((H : SSet.{u}) ◁ c) ≫ f =
        (horn₂₀.ι₀₁ ▷ (Δ[0] : SSet.{u})) ≫ snd (H : SSet.{u}) Δ[0] ≫ c ≫ v
      rw [← whisker_exchange_assoc, he, CartesianMonoidalCategory.whiskerRight_snd_assoc]
      exact hV a
    · change (horn₂₀.ι₀₂ ▷ (Δ[0] : SSet.{u})) ≫ ((H : SSet.{u}) ◁ c) ≫ f =
        (horn₂₀.ι₀₂ ▷ (Δ[0] : SSet.{u})) ≫ snd (H : SSet.{u}) Δ[0] ≫ c ≫ v
      rw [← whisker_exchange_assoc, hs, CartesianMonoidalCategory.whiskerRight_snd_assoc]
      calc
        ((Δ[1] : SSet.{u}) ◁ c) ≫ s = snd (Δ[1] : SSet.{u}) Δ[0] ≫ c ≫ src :=
          CartesianMonoidalCategory.whiskerLeft_snd_assoc _ _ _
        _ = snd (Δ[1] : SSet.{u}) Δ[0] ≫ c ≫ v :=
          congrArg (snd (Δ[1] : SSet.{u}) Δ[0] ≫ ·) (sourceVertex a)
  obtain ⟨m, hm, hMV⟩ := exists_firstOuterTwoHorn_extension_of_vertex_constant f v allVertices
  refine ⟨m, ?_, ?_, hMV⟩
  · rw [← horn.ι_ι (0 : Fin 3) (2 : Fin 3) (by decide), comp_whiskerRight, Category.assoc, hm]
    exact he
  · rw [← horn.ι_ι (0 : Fin 3) (1 : Fin 3) (by decide), comp_whiskerRight, Category.assoc, hm]
    exact hs

end

end LeanFormalizations.Quasicategories
