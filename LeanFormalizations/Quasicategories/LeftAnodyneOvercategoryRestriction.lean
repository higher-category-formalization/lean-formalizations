module

public import LeanFormalizations.Quasicategories.JoinedRestrictionLifting
public import LeanFormalizations.Quasicategories.UndercategoryRelativeLeftFibration
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration

/-!
# Restrictions of simplicial slices

For a monomorphic shape map into a quasicategory, undercategory
restriction is a left fibration. This is the terminal-base case of
the relative undercategory comparison in HTT Proposition 2.1.2.1.
Right-anodyne restrictions of undercategories lift all monomorphisms
by the terminal case of HTT Proposition 2.1.2.5.
The join lifting transfer then proves that overcategory restriction
along a left anodyne map lifts all monomorphisms, as used for the
representable limit comparison in Cnossen Definition 1.7.1.
-/

public section

open CategoryTheory Limits MorphismProperty

universe u

namespace LeanFormalizations.Quasicategories

private noncomputable def isTerminal_joinExtensions_of_terminal {K : SSet.{u}}
    (p : K ⟶ (⊤_ SSet.{u})) : IsTerminal (joinExtensions p) := by
  let adj := simplicialJoinUnderLeftAdjunction K
  refine IsTerminal.ofUniqueHom
    (fun T ↦ (adj.homEquiv T (Under.mk p)) (Under.homMk (terminal.from _) (terminalIsTerminal.hom_ext _ _)))
    (fun T f ↦ ?_)
  apply (adj.homEquiv T (Under.mk p)).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Under.UnderMorphism.ext
  exact terminalIsTerminal.hom_ext _ _

/-- Restricting an undercategory along a monomorphism in a quasicategory
gives a left fibration. -/
theorem leftFibrations_joinExtensionsRestrict_of_mono {A B X : SSet.{u}} [SSet.Quasicategory X]
    (j : A ⟶ B) [Mono j] (p : B ⟶ X) :
    leftFibrations (joinExtensionsRestrict j p) := by
  let q := terminal.from X
  let rightMap := joinExtensionsRestrict j (p ≫ q)
  have : IsIso rightMap :=
    isIso_of_isTerminal (isTerminal_joinExtensions_of_terminal (p ≫ q))
      (isTerminal_joinExtensions_of_terminal (j ≫ p ≫ q)) rightMap
  let cmp := joinExtensionsRelativeComparison j p q
  let π := pullback.fst (joinExtensionsPostcomp (j ≫ p) q ≫ (joinExtensionsAssocIso j p q).hom) rightMap
  have hcmp : leftFibrations cmp := leftFibrations_joinExtensionsRelativeComparison j p (terminal.from X)
  have hπ : leftFibrations π := rlp_of_isIso leftHornInclusions π
  have eq : cmp ≫ π = joinExtensionsRestrict j p := joinExtensionsRelativeComparison_fst j p q
  rw [← eq]
  exact leftFibrations.comp_mem cmp π hcmp hπ

/-- Restriction of an undercategory along a right-anodyne map in a
quasicategory lifts against every simplicial monomorphism. -/
theorem rlp_monomorphisms_joinExtensionsRestrict_of_rightAnodyne
    {K L X : SSet.{u}} [SSet.Quasicategory X] (k : K ⟶ L)
    (hk : rightAnodyneExtensions k) (p : L ⟶ X) :
    (monomorphisms SSet.{u}).rlp (joinExtensionsRestrict k p) := by
  let q := terminal.from X
  let rightMap := joinExtensionsRestrict k (p ≫ q)
  have : IsIso rightMap :=
    isIso_of_isTerminal (isTerminal_joinExtensions_of_terminal (p ≫ q))
      (isTerminal_joinExtensions_of_terminal (k ≫ p ≫ q)) rightMap
  let cmp := joinExtensionsRelativeComparison k p q
  let π := pullback.fst
    (joinExtensionsPostcomp (k ≫ p) q ≫ (joinExtensionsAssocIso k p q).hom) rightMap
  have hcmp : (monomorphisms SSet.{u}).rlp cmp :=
    rlp_monomorphisms_joinExtensionsRelativeComparison_of_rightAnodyne k hk p (terminal.from X)
  rw [← joinExtensionsRelativeComparison_fst k p q]
  exact (monomorphisms SSet.{u}).rlp.comp_mem cmp π hcmp (rlp_of_isIso _ π)

/-- Restricting an overcategory along a monomorphism in a quasicategory gives a right
fibration. The adjoint lifting comparison turns a right horn test into a right-anodyne
undercategory restriction. -/
theorem rightFibrations_leftJoinExtensionsRestrict_of_mono
    {K L X : SSet.{u}} [X.Quasicategory] (k : K ⟶ L) [Mono k] (p : L ⟶ X) :
    rightFibrations (leftJoinExtensionsRestrict k p) := by
  intro A B j hj
  have ha : rightAnodyneExtensions j := by
    intro E F f hf
    exact hf j hj
  exact hasLiftingProperty_leftJoinExtensionsRestrict_of_joinExtensionsRestrict j k p
    (fun q ↦ (rlp_monomorphisms_joinExtensionsRestrict_of_rightAnodyne j ha q) k inferInstance)

/-- Restriction of an overcategory along a left anodyne map lifts every
simplicial monomorphism. -/
theorem rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne
    {K L X : SSet.{u}} [SSet.Quasicategory X] (i : K ⟶ L) (hi : leftAnodyneExtensions i)
    (p : L ⟶ X) : (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRestrict i p) := by
  intro A B j hj
  have : Mono j := hj
  exact hasLiftingProperty_leftJoinExtensionsRestrict_of_joinExtensionsRestrict j i p
    (fun q ↦ hi _ (leftFibrations_joinExtensionsRestrict_of_mono j q))

end LeanFormalizations.Quasicategories
