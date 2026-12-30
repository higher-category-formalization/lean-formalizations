module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Equivalence invariance of the existence of a left adjoint

Riehl–Verity, Elements of ∞-Category Theory, Proposition 2.1.13.
The original equivalent functor is supplied together with the two
endpoint equivalences and the actual invertible comparison square.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

namespace LeanFormalizations.CategoryTheory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- Transport the given adjunction to the specified isomorphic right adjoint.
Both transported cells are the literal whiskered images, not fresh choices. -/
def transportSpecifiedRightAdjunction {a b : B} {l : a ⟶ b} {r r' : b ⟶ a}
    (adj : l ⊣ r) (i : r ≅ r') : l ⊣ r' where
  unit := adj.unit ≫ l ◁ i.hom
  counit := i.inv ▷ l ≫ adj.counit
  left_triangle := by
    calc
      _ = adj.unit ▷ l ⊗≫ l ◁ ((i.hom ≫ i.inv) ▷ l) ⊗≫ l ◁ adj.counit := by
        bicategory
      _ = leftZigzag adj.unit adj.counit := by
        rw [i.hom_inv_id]
        bicategory
      _ = _ := adj.left_triangle
  right_triangle := by
    calc
      _ = 𝟙 _ ⊗≫ r' ◁ adj.unit ⊗≫
          (r' ◁ (l ◁ i.hom) ≫ i.inv ▷ (l ≫ r')) ⊗≫
          adj.counit ▷ r' ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ (r' ◁ adj.unit ≫ i.inv ▷ (l ≫ r)) ⊗≫
          r ◁ l ◁ i.hom ⊗≫ adj.counit ▷ r' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange i.inv (l ◁ i.hom)]
        bicategory
      _ = 𝟙 _ ⊗≫ i.inv ▷ (𝟙 a) ⊗≫ r ◁ adj.unit ⊗≫
          ((r ≫ l) ◁ i.hom ≫ adj.counit ▷ r') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange i.inv adj.unit]
        bicategory
      _ = i.inv ▷ (𝟙 a) ⊗≫ rightZigzag adj.unit adj.counit ⊗≫
          (𝟙 b) ◁ i.hom := by
        rw [whisker_exchange adj.counit i.hom]
        bicategory
      _ = _ := by
        rw [adj.right_triangle]
        calc
          _ = (ρ_ r').hom ≫ i.inv ≫ i.hom ≫ (λ_ r').inv := by bicategory
          _ = _ := by simp

/-- The actual comparison to the equivalent proposed right adjoint, obtained
from the given commutative square and the endpoint inverse data. -/
def equivalentRightComparison {a a' b b' : B} {u : a ⟶ b} {u' : a' ⟶ b'}
    (eA : Bicategory.Equivalence a' a) (eB : Bicategory.Equivalence b' b)
    (φ : eA.hom ≫ u ≅ u' ≫ eB.hom) :
    (eA.hom ≫ u) ≫ eB.inv ≅ u' :=
  whiskerRightIso φ eB.inv ≪≫ (α_ u' eB.hom eB.inv) ≪≫
    whiskerLeftIso u' eB.unit.symm ≪≫ (ρ_ u')

/-- The comparison for the converse, with the same given square. -/
def equivalentRightComparisonBack {a a' b b' : B} {u : a ⟶ b} {u' : a' ⟶ b'}
    (eA : Bicategory.Equivalence a' a) (eB : Bicategory.Equivalence b' b)
    (φ : eA.hom ≫ u ≅ u' ≫ eB.hom) :
    (eA.inv ≫ u') ≫ eB.hom ≅ u :=
  (α_ eA.inv u' eB.hom) ≪≫ whiskerLeftIso eA.inv φ.symm ≪≫
    (α_ eA.inv eA.hom u).symm ≪≫ whiskerRightIso eA.counit u ≪≫ (λ_ u)

/-- With an actual left adjoint f to u, the specified equivalent u' has the
displayed composite left adjoint, transported along the actual square. -/
def equivalentRightAdjunction {a a' b b' : B} {u : a ⟶ b} {u' : a' ⟶ b'}
    {f : b ⟶ a} (adj : f ⊣ u)
    (eA : Bicategory.Equivalence a' a) (eB : Bicategory.Equivalence b' b)
    (φ : eA.hom ≫ u ≅ u' ≫ eB.hom) :
    eB.hom ≫ (f ≫ eA.inv) ⊣ u' :=
  transportSpecifiedRightAdjunction
    (eB.adj.comp (adj.comp
      (Bicategory.Equivalence.mkOfAdjointifyCounit eA.counit.symm eA.unit.symm).adj))
    (equivalentRightComparison eA eB φ)

/-- Conversely the actual left adjoint to u' supplies this displayed
left adjoint to the original u using the same square. -/
def equivalentRightAdjunctionBack {a a' b b' : B} {u : a ⟶ b} {u' : a' ⟶ b'}
    {f' : b' ⟶ a'} (adj' : f' ⊣ u')
    (eA : Bicategory.Equivalence a' a) (eB : Bicategory.Equivalence b' b)
    (φ : eA.hom ≫ u ≅ u' ≫ eB.hom) :
    eB.inv ≫ (f' ≫ eA.hom) ⊣ u :=
  transportSpecifiedRightAdjunction
    ((Bicategory.Equivalence.mkOfAdjointifyCounit eB.counit.symm eB.unit.symm).adj.comp
      (adj'.comp eA.adj))
    (equivalentRightComparisonBack eA eB φ)

/-- Proposition 2.1.13 for arbitrary bicategorical equivalent endpoints
and the actual supplied invertible square. -/
theorem rightAdjoint_iff_equivalentSquare {a a' b b' : B} {u : a ⟶ b} {u' : a' ⟶ b'}
    (eA : Bicategory.Equivalence a' a) (eB : Bicategory.Equivalence b' b)
    (φ : eA.hom ≫ u ≅ u' ≫ eB.hom) :
    IsRightAdjoint u ↔ IsRightAdjoint u' := by
  constructor
  · intro hu
    rcases hu.nonempty with ⟨L⟩
    exact IsRightAdjoint.mk (equivalentRightAdjunction L.adj eA eB φ)
  · intro hu'
    rcases hu'.nonempty with ⟨L'⟩
    exact IsRightAdjoint.mk (equivalentRightAdjunctionBack L'.adj eA eB φ)

/-- The same claim starting from independently supplied raw inverse
equivalence cells, with no pre-existing coherence of these cells assumed.
Adjointification retains the given four arrows and the original square. -/
theorem rightAdjoint_iff_rawEquivalentSquare {a a' b b' : B}
    {u : a ⟶ b} {u' : a' ⟶ b'}
    {k : a' ⟶ a} {k' : a ⟶ a'} {h : b' ⟶ b} {h' : b ⟶ b'}
    (ηk : 𝟙 a' ≅ k ≫ k') (εk : k' ≫ k ≅ 𝟙 a)
    (ηh : 𝟙 b' ≅ h ≫ h') (εh : h' ≫ h ≅ 𝟙 b)
    (φ : k ≫ u ≅ u' ≫ h) :
    IsRightAdjoint u ↔ IsRightAdjoint u' := by
  let eA : Bicategory.Equivalence a' a := Bicategory.Equivalence.mkOfAdjointifyCounit ηk εk
  let eB : Bicategory.Equivalence b' b := Bicategory.Equivalence.mkOfAdjointifyCounit ηh εh
  have hφ : eA.hom ≫ u ≅ u' ≫ eB.hom := by
    change k ≫ u ≅ u' ≫ h
    exact φ
  exact rightAdjoint_iff_equivalentSquare eA eB hφ

end LeanFormalizations.CategoryTheory

end
