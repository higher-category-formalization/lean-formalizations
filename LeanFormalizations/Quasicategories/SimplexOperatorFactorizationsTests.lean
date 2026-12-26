module

import LeanFormalizations.Quasicategories.SimplexOperatorFactorizations
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/- RV 1.1.1, original entire notation and factorization scope. Ordinary
   consumer; all generic statements use actual simplex/presheaf objects.
   Concrete control has genuine nontrivial two-step epi and mono parts. -/

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace RV111Native

open LeanFormalizations.SimplexOperatorFactorizations

universe u

example : SSet.{u} = (SimplexCategoryᵒᵖ ⥤ Type u) := rfl

example (n m : ℕ) :
    (⦋n⦌ ⟶ ⦋m⦌) ≃ (Fin (n + 1) →o Fin (m + 1)) :=
  SimplexCategory.homEquivOrderHom

theorem face_omits_exactly {n : ℕ} (i : Fin (n + 2)) :
    Set.range (SimplexCategory.δ i).toOrderHom = {i}ᶜ :=
  Fin.range_succAboveOrderEmb i

-- Actual fiber description: the extra preimage is i.castSucc, plus the
-- canonical section avoiding i.castSucc. This distinguishes all fibers.
theorem sigma_fiber {n : ℕ} (i k : Fin (n + 1)) (j : Fin (n + 2)) :
    (SimplexCategory.σ i).toOrderHom j = k ↔
      (j = i.castSucc ∧ k = i) ∨ j = i.castSucc.succAbove k := by
  change i.predAbove j = k ↔
    (j = i.castSucc ∧ k = i) ∨ j = i.castSucc.succAbove k
  constructor
  · intro h
    by_cases hj : j = i.castSucc
    · exact Or.inl ⟨hj, by simpa [hj] using h.symm⟩
    · right
      exact (by simpa only [h] using Fin.succAbove_predAbove (p := i) hj :
        i.castSucc.succAbove k = j).symm
  · rintro (⟨hj, hk⟩ | rfl)
    · exact (congrArg (fun j => i.predAbove j) hj).trans
        ((Fin.predAbove_castSucc_self i).trans hk.symm)
    · exact Fin.predAbove_succAbove i k

theorem sigma_doubles_exactly {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (SimplexCategory.σ i).toOrderHom j = i ↔ j = i.castSucc ∨ j = i.succ := by
  rw [sigma_fiber]
  simp

example {n : ℕ} (i : Fin (n + 2)) : Mono (SimplexCategory.δ i) := inferInstance
example {n : ℕ} (i : Fin (n + 1)) : Epi (SimplexCategory.σ i) := inferInstance

example {a b : SimplexCategory} (f : a ⟶ b) :
    Mono f ↔ elementaryFaces.multiplicativeClosure f := by
  rw [facesClosure_eq_monomorphisms]

example {a b : SimplexCategory} (f : a ⟶ b) :
    Epi f ↔ elementaryDegeneracies.multiplicativeClosure f := by
  rw [degeneraciesClosure_eq_epimorphisms]

example {a b : SimplexCategory} (f : a ⟶ b) :
    elementaryDegeneracies.multiplicativeClosure (factorThruImage f) ∧
    elementaryFaces.multiplicativeClosure (image.ι f) ∧
    factorThruImage f ≫ image.ι f = f := finiteImageFactorization f

example {a b c : SimplexCategory} (f : a ⟶ c) (e : a ⟶ b) (i : b ⟶ c)
    [Epi e] [Mono i] (fac : e ≫ i = f) :
    ∃ h : image f = b, factorThruImage f ≫ eqToHom h = e ∧
      eqToHom h ≫ i = image.ι f := strictImageFactorization f e i fac

-- The standard simplex is the actual representable, and restriction along
-- each face/degeneracy is the actual right presheaf action on a Yoneda probe.
example (X : SSet.{u}) (n : ℕ) : (Δ[n] ⟶ X) ≃ X _⦋n⦌ := SSet.yonedaEquiv

example (n m : ℕ) : (Δ[n] : SSet.{u}) _⦋m⦌ ≃ (⦋m⦌ ⟶ ⦋n⦌) :=
  SSet.stdSimplex.objEquiv

example (X : SSet.{u}) {n : ℕ} (x : X _⦋n + 1⦌) (i : Fin (n + 2)) :
    SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm x =
      SSet.yonedaEquiv.symm (X.δ i x) :=
  SSet.stdSimplex.δ_comp_yonedaEquiv_symm x i

example (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) (i : Fin (n + 1)) :
    SSet.stdSimplex.σ i ≫ SSet.yonedaEquiv.symm x =
      SSet.yonedaEquiv.symm (X.σ i x) :=
  SSet.stdSimplex.σ_comp_yonedaEquiv_symm x i

theorem boundary_generated_by_faces (n : ℕ) :
    SSet.boundary.{u} (n + 1) =
      ⨆ (i : Fin (n + 2)), SSet.Subcomplex.range (SSet.stdSimplex.δ i) := by
  rw [SSet.boundary_eq_iSup]
  simp only [SSet.stdSimplex.range_δ]

theorem horn_generated_by_other_faces (n : ℕ) (i : Fin (n + 2)) :
    SSet.horn.{u} (n + 1) i =
      ⨆ (j : ({i}ᶜ : Set (Fin (n + 2)))), SSet.Subcomplex.range (SSet.stdSimplex.δ j.1) := by
  rw [SSet.horn_eq_iSup]
  simp only [SSet.stdSimplex.range_δ]

theorem horn_inside_boundary (n : ℕ) (i : Fin (n + 1)) :
    SSet.horn.{u} n i ≤ SSet.boundary n := by
  rw [SSet.horn_eq_iSup]
  exact iSup_le (fun j ↦ SSet.face_singleton_compl_le_boundary (n := n) j.1)

example : SSet.boundary.{u} 0 = ⊥ := SSet.boundary_zero

-- A nontrivial root-visible actual moving map [3] -> [3] taking 0,1,2 to 0
-- and 3 to 3; neither its epi factor nor its mono factor is an identity.
def up : ⦋1⦌ ⟶ ⦋3⦌ :=
  SimplexCategory.δ (n := 1) (1 : Fin 3) ≫ SimplexCategory.δ (n := 2) (2 : Fin 4)

def down : ⦋3⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.σ (n := 2) (0 : Fin 3) ≫ SimplexCategory.σ (n := 1) (0 : Fin 2)

def mixed : ⦋3⦌ ⟶ ⦋3⦌ := down ≫ up

theorem mixed_coordinates :
    mixed.toOrderHom (0 : Fin 4) = 0 ∧ mixed.toOrderHom (1 : Fin 4) = 0 ∧
      mixed.toOrderHom (2 : Fin 4) = 0 ∧ mixed.toOrderHom (3 : Fin 4) = 3 := by
  decide

theorem actual_face_composite : elementaryFaces.multiplicativeClosure up := by
  rw [facesClosure_eq_monomorphisms]
  change Mono up
  dsimp [up]
  infer_instance

theorem actual_degeneracy_composite : elementaryDegeneracies.multiplicativeClosure down := by
  rw [degeneraciesClosure_eq_epimorphisms]
  change Epi down
  dsimp [down]
  infer_instance

theorem actual_strict_factorization :
    ∃ h : image mixed = ⦋1⦌, factorThruImage mixed ≫ eqToHom h = down ∧
      eqToHom h ≫ up = image.ι mixed := by
  let _ : Epi down := by
    dsimp [down]
    infer_instance
  let _ : Mono up := by
    dsimp [up]
    infer_instance
  exact strictImageFactorization mixed down up rfl

theorem not_face_down : ¬ elementaryFaces.multiplicativeClosure down := by
  rw [facesClosure_eq_monomorphisms]
  change ¬ Mono down
  intro h
  have hInj := SimplexCategory.mono_iff_injective.mp h
  have he : down.toOrderHom (0 : Fin 4) = down.toOrderHom (1 : Fin 4) := by decide
  exact (by decide : (0 : Fin 4) ≠ 1) (hInj he)

theorem not_degeneracy_up : ¬ elementaryDegeneracies.multiplicativeClosure up := by
  rw [degeneraciesClosure_eq_epimorphisms]
  change ¬ Epi up
  intro h
  have hSurj := SimplexCategory.epi_iff_surjective.mp h
  obtain ⟨a, ha⟩ := hSurj (1 : Fin 4)
  have hn : ∀ a : Fin 2, up.toOrderHom a ≠ (1 : Fin 4) := by decide
  exact hn a ha

-- A genuine positive and negative edge control for the same inner 2-horn.
example :
    (SSet.stdSimplex.objEquiv (n := ⦋2⦌) (m := op ⦋1⦌)).symm
        (SimplexCategory.δ (0 : Fin 3)) ∈ (SSet.horn.{0} 2 1).obj (op ⦋1⦌) := by
  exact (SSet.objEquiv_symm_δ_mem_horn_iff (0 : Fin 3) (1 : Fin 3)).2 (by decide)

example :
    (SSet.stdSimplex.objEquiv (n := ⦋2⦌) (m := op ⦋1⦌)).symm
        (SimplexCategory.δ (1 : Fin 3)) ∉ (SSet.horn.{0} 2 1).obj (op ⦋1⦌) :=
  (SSet.objEquiv_symm_δ_notMem_horn_iff (1 : Fin 3) (1 : Fin 3)).2 rfl

end RV111Native

#check LeanFormalizations.SimplexOperatorFactorizations.elementaryFaces
#check LeanFormalizations.SimplexOperatorFactorizations.elementaryDegeneracies
#check LeanFormalizations.SimplexOperatorFactorizations.facesClosure_eq_monomorphisms
#check LeanFormalizations.SimplexOperatorFactorizations.degeneraciesClosure_eq_epimorphisms
#check LeanFormalizations.SimplexOperatorFactorizations.finiteImageFactorization
#check LeanFormalizations.SimplexOperatorFactorizations.strictImageFactorization
#check SimplexCategory.homEquivOrderHom
#check SimplexCategory.δ
#check SimplexCategory.σ
#check SimplexCategory.mono_iff_injective
#check SimplexCategory.epi_iff_surjective
#check SimplexCategory.image_eq
#check SimplexCategory.image_ι_eq
#check SimplexCategory.factorThruImage_eq
#check SSet
#check SSet.stdSimplex
#check SSet.yonedaEquiv
#check SSet.stdSimplex.δ_comp_yonedaEquiv_symm
#check SSet.stdSimplex.σ_comp_yonedaEquiv_symm
#check SSet.boundary_eq_iSup
#check SSet.horn_eq_iSup
#check SSet.stdSimplex.range_δ

#print axioms LeanFormalizations.SimplexOperatorFactorizations.facesClosure_eq_monomorphisms
#print axioms LeanFormalizations.SimplexOperatorFactorizations.degeneraciesClosure_eq_epimorphisms
#print axioms LeanFormalizations.SimplexOperatorFactorizations.finiteImageFactorization
#print axioms LeanFormalizations.SimplexOperatorFactorizations.strictImageFactorization
#print axioms SimplexCategory.homEquivOrderHom
#print axioms SimplexCategory.mono_iff_injective
#print axioms SimplexCategory.epi_iff_surjective
#print axioms SimplexCategory.image_eq
#print axioms SimplexCategory.image_ι_eq
#print axioms SimplexCategory.factorThruImage_eq
#print axioms SSet.yonedaEquiv
#print axioms SSet.stdSimplex.δ_comp_yonedaEquiv_symm
#print axioms SSet.stdSimplex.σ_comp_yonedaEquiv_symm
#print axioms SSet.boundary_eq_iSup
#print axioms SSet.horn_eq_iSup
#print axioms SSet.stdSimplex.range_δ
#print axioms RV111Native.face_omits_exactly
#print axioms RV111Native.sigma_fiber
#print axioms RV111Native.sigma_doubles_exactly
#print axioms RV111Native.boundary_generated_by_faces
#print axioms RV111Native.horn_generated_by_other_faces
#print axioms RV111Native.horn_inside_boundary
#print axioms RV111Native.mixed_coordinates
#print axioms RV111Native.actual_face_composite
#print axioms RV111Native.actual_degeneracy_composite
#print axioms RV111Native.actual_strict_factorization
#print axioms RV111Native.not_face_down
#print axioms RV111Native.not_degeneracy_up
