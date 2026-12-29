module

import LeanFormalizations.Quasicategories.RightFibrationSliceModel
import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.RightFibrationSliceModelTests

open RightFibrationCategory

noncomputable section

-- An actual model witness on the empty slice. Every structure arrow, hence
-- every map in the slice, is an isomorphism. This is only a consistency test.
private abbrev E := ⊥_ SSet.{0}

private theorem iso_left {X Y : Over E} (f : X ⟶ Y) : IsIso f.left := by
  have : IsIso Y.hom := initial_isIso_to Y.hom
  rw [← isIso_comp_right_iff _ Y.hom, f.w]
  exact initial_isIso_to X.hom

private theorem iso {X Y : Over E} (f : X ⟶ Y) : IsIso f := by
  have : IsIso ((Over.forget E).map f) := iso_left f
  exact isIso_of_reflects_iso f (Over.forget E)

local instance : CategoryWithFibrations (Over E) := ⟨isomorphisms _⟩
local instance : CategoryWithCofibrations (Over E) := ⟨isomorphisms _⟩
local instance : CategoryWithWeakEquivalences (Over E) := ⟨isomorphisms _⟩

local instance : ModelCategory (Over E) where
  categoryWithCofibrations := inferInstance
  categoryWithFibrations := inferInstance
  categoryWithWeakEquivalences := inferInstance
  cm2 := inferInstanceAs (isomorphisms (Over E)).HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs (isomorphisms (Over E)).IsStableUnderRetracts
  cm3b := inferInstanceAs (isomorphisms (Over E)).IsStableUnderRetracts
  cm3c := inferInstanceAs (isomorphisms (Over E)).IsStableUnderRetracts
  cm4a i p _ _ _ := by have := iso p; infer_instance
  cm4b i p _ _ _ := by have := iso p; infer_instance
  cm5a := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, Category.id_comp _, ⟨iso _, iso _⟩, iso _⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, Category.id_comp _, iso _, ⟨iso _, iso _⟩⟩⟩⟩

private theorem empty_model : IsContravariantModel E where
  cof f := by have := iso f; exact iff_of_true ⟨iso f⟩ inferInstance
  fibrant X := by
    have : IsIso X.hom := initial_isIso_to X.hom
    exact iff_of_true ((isFibrant_iff _).2 ⟨iso _⟩) (rightFibrations.of_isIso _)
  fib f _ _ := by have := iso_left f; exact iff_of_true ⟨iso f⟩ (rightFibrations.of_isIso _)

private theorem empty_localization :
    (sliceComponents E).IsLocalization (weakEquivalences (Over E)) :=
  empty_model.isLocalization

end

section

private abbrev P := (Δ[0] : SSet.{0})
private abbrev I := (Δ[1] : SSet.{0})
private abbrev first : P ⟶ I := stdSimplex.δ (1 : Fin 2)
private abbrev last : P ⟶ I := stdSimplex.δ (0 : Fin 2)
private abbrev collapse : I ⟶ P := stdSimplex.isTerminalObj₀.from I

-- The tests use the supplied weak equivalences directly. Neither proof
-- assumes that a pointwise equivalence gives a weak equivalence.
private theorem endpoints [ModelCategory (Over I)] (M : IsContravariantModel I) :
    WeakEquivalence (finalityTriangle last (𝟙 I)) ∧
      ¬ WeakEquivalence (finalityTriangle first (𝟙 I)) :=
  ⟨(M.weakEquivalence_iff_isRightCofinal _ (rightFibrations.id_mem I)).2
    isRightCofinal_terminalEndpoint, fun h ↦ not_isRightCofinal_initialEndpoint
      ((M.weakEquivalence_iff_isRightCofinal _ (rightFibrations.id_mem I)).1 h)⟩

-- Over the point both vertices are inverted. In particular, replacing
-- “right fibration” by “arbitrary arrow” in the single-target test fails.
private theorem collapse_test [ModelCategory (Over P)] (M : IsContravariantModel P) :
    WeakEquivalence (finalityTriangle first collapse) ∧ ¬ rightFibrations collapse := by
  have h (v : P ⟶ I) : IsRightCofinal (v ≫ collapse) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (v ≫ collapse) (𝟙 P)]
    exact isRightCofinal_of_rightAnodyne (rightFibrations.llp.id_mem _)
  let i := finalityTriangle first collapse
  let p : Over.mk collapse ⟶ Over.mk (𝟙 P) := Over.homMk collapse (Category.comp_id _)
  have : WeakEquivalence p := (M.weakEquivalence_iff_isRightCofinal p
    (rightFibrations.id_mem P)).2 ((isRightCofinal_comp_iff isRightCofinal_terminalEndpoint
      collapse).1 (h last))
  have : WeakEquivalence (i ≫ p) :=
    (M.weakEquivalence_iff_isRightCofinal (i ≫ p) (rightFibrations.id_mem P)).2 (h first)
  have hi := weakEquivalence_of_postcomp i p
  exact ⟨hi, fun hc ↦ not_isRightCofinal_initialEndpoint
    ((M.weakEquivalence_iff_isRightCofinal i hc).1 hi)⟩

end

-- Check all clauses of 4.1.9 against the universal model predicate, and
-- apply the result to the actual component mate on unrelated detecting bases.
section

open SimplicialComponents
universe u
variable [∀ T : SSet.{u}, ModelCategory (Over T)]
    (models : ∀ T : SSet.{u}, IsContravariantModel T) {A B C : SSet.{u}}

include models

private theorem mono_test (f : A ⟶ B) [Mono f] :
    rightAnodyneExtensions f ↔ ∀ (T : SSet.{u}) (q : B ⟶ T),
      WeakEquivalence (Over.homMk f rfl : Over.mk (f ≫ q) ⟶ Over.mk q) :=
  (rightAnodyne_iff_isRightCofinal f).trans (isRightCofinal_iff_forall_weakEquivalence models f)

private theorem factorization_test (f : A ⟶ B) :
    (∀ (T : SSet.{u}) (q : B ⟶ T), WeakEquivalence (finalityTriangle f q)) ↔
      ∃ (D : SSet.{u}) (i : A ⟶ D) (p : D ⟶ B), i ≫ p = f ∧
        rightAnodyneExtensions i ∧ (monomorphisms SSet.{u}).rlp p :=
  (isRightCofinal_iff_forall_weakEquivalence models f).symm.trans
    (isRightCofinal_iff_exists_factorization f)

private theorem least_test :
    IsLeast {W : MorphismProperty SSet.{u} | W.IsStableUnderComposition ∧
      W.HasOfPrecompProperty W ∧ rightAnodyneExtensions ≤ W}
      (fun _ Y f ↦ ∀ (T : SSet.{u}) (q : Y ⟶ T), WeakEquivalence (finalityTriangle f q)) := by
  have e : (fun _ Y (f : _ ⟶ Y) ↦ ∀ (T : SSet.{u}) (q : Y ⟶ T),
      WeakEquivalence (finalityTriangle f q) : MorphismProperty SSet.{u}) =
      (fun _ _ f ↦ IsRightCofinal f) := by
    funext X Y f
    exact propext (isRightCofinal_iff_forall_weakEquivalence models f).symm
  rw [e]
  exact isLeast_isRightCofinal

private theorem mate_test {A' B' D : SSet.{u}} {a : A' ⟶ A} {q : A' ⟶ B'} {p : A ⟶ B} {b : B' ⟶ B}
    (sq : IsPullback a q p b) (r : A ⟶ C) (s : B ⟶ D)
    (hr : rightFibrations r) (hs : rightFibrations s)
    (hb : WeakEquivalence (finalityTriangle b s)) :
    IsIso ((derivedComponentBaseChange sq.flip.w).app ((projection _).obj (identityFibration B'))) ↔
      WeakEquivalence (finalityTriangle a r) :=
  (isIso_baseChange_identity_iff_sliceComponents sq r s hr hs
    (((models D).weakEquivalence_iff_isIso _).1 hb)).trans
    ((models C).weakEquivalence_iff_isIso _).symm

end

end LeanFormalizations.Quasicategories.RightFibrationSliceModelTests
