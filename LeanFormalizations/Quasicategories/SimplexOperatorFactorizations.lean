module

public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Finite face and degeneracy factorizations in the simplex category

The face and degeneracy classes are the finite multiplicative closures of the
actual elementary operators. The canonical image factorization is strict:
the middle ordinal and both maps are determined, not just up to isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

open scoped Simplicial

namespace LeanFormalizations.SimplexOperatorFactorizations

/-- All elementary face maps. -/
def elementaryFaces : MorphismProperty SimplexCategory :=
  MorphismProperty.ofHoms
    (fun p : Σ n : ℕ, Fin (n + 2) ↦ SimplexCategory.δ (n := p.1) p.2)

/-- All elementary degeneracy maps. -/
def elementaryDegeneracies : MorphismProperty SimplexCategory :=
  MorphismProperty.ofHoms
    (fun p : Σ n : ℕ, Fin (n + 1) ↦ SimplexCategory.σ (n := p.1) p.2)

/-- Every monomorphism is a finite composite of elementary faces, and conversely. -/
theorem facesClosure_eq_monomorphisms :
    elementaryFaces.multiplicativeClosure = MorphismProperty.monomorphisms SimplexCategory := by
  apply le_antisymm
  · rw [MorphismProperty.multiplicativeClosure_le_iff, elementaryFaces,
      MorphismProperty.ofHoms_le_iff]
    intro p
    change Mono (SimplexCategory.δ (n := p.1) p.2)
    infer_instance
  · intro x y f hf
    let _ : Mono f := hf
    refine SimplexCategory.mono_induction
      (motive := elementaryFaces.multiplicativeClosure)
      (fun a ↦ .id a) ?_ f
    intro a b g i hg
    refine .comp_of g (SimplexCategory.δ i) hg ?_
    unfold elementaryFaces
    exact MorphismProperty.ofHoms.mk
      (f := fun p : Σ n : ℕ, Fin (n + 2) ↦ SimplexCategory.δ (n := p.1) p.2)
      (⟨b.len, i⟩ : Σ n : ℕ, Fin (n + 2))

/-- Every epimorphism is a finite composite of elementary degeneracies, and conversely. -/
theorem degeneraciesClosure_eq_epimorphisms :
    elementaryDegeneracies.multiplicativeClosure = MorphismProperty.epimorphisms SimplexCategory := by
  apply le_antisymm
  · rw [MorphismProperty.multiplicativeClosure_le_iff, elementaryDegeneracies,
      MorphismProperty.ofHoms_le_iff]
    intro p
    change Epi (SimplexCategory.σ (n := p.1) p.2)
    infer_instance
  · intro x y f hf
    let _ : Epi f := hf
    refine SimplexCategory.epi_induction
      (motive := elementaryDegeneracies.multiplicativeClosure)
      (fun a ↦ .id a) ?_ f
    intro a b g i hg
    refine elementaryDegeneracies.multiplicativeClosure.comp_mem (SimplexCategory.σ i) g
      (.of _ ?_) hg
    unfold elementaryDegeneracies
    exact MorphismProperty.ofHoms.mk
      (f := fun p : Σ n : ℕ, Fin (n + 1) ↦ SimplexCategory.σ (n := p.1) p.2)
      (⟨a.len, i⟩ : Σ n : ℕ, Fin (n + 1))

/-- The actual canonical image factorization has a finite degeneracy part and a finite face part. -/
theorem finiteImageFactorization {a b : SimplexCategory} (f : a ⟶ b) :
    elementaryDegeneracies.multiplicativeClosure (factorThruImage f) ∧
    elementaryFaces.multiplicativeClosure (image.ι f) ∧
    factorThruImage f ≫ image.ι f = f := by
  rw [degeneraciesClosure_eq_epimorphisms, facesClosure_eq_monomorphisms]
  exact ⟨inferInstance, inferInstance, image.fac f⟩

/-- Any epi-mono factorization agrees strictly with the canonical image factorization,
including both transported maps and the middle ordinal. -/
theorem strictImageFactorization {a b c : SimplexCategory} (f : a ⟶ c)
    (e : a ⟶ b) (i : b ⟶ c) [Epi e] [Mono i] (fac : e ≫ i = f) :
    ∃ h : image f = b, factorThruImage f ≫ eqToHom h = e ∧
      eqToHom h ≫ i = image.ι f := by
  have h : image f = b := SimplexCategory.image_eq fac
  subst b
  refine ⟨rfl, ?_, ?_⟩
  · simpa using SimplexCategory.factorThruImage_eq fac
  · simpa using (SimplexCategory.image_ι_eq fac).symm

end LeanFormalizations.SimplexOperatorFactorizations
