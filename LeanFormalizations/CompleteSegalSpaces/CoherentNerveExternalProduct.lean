module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveAdjunction
public import LeanFormalizations.CompleteSegalSpaces.VerticalSimplexAdjunction

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

import Mathlib.CategoryTheory.HomCongr

/-!
# Coherent realization of external products with vertical simplices

The horizontal column in vertical degree `n` of the coherent nerve of `A`
is the simplicial exponential `A^{I[n]}`. By uniqueness of left adjoints,
coherent realization sends `B □ Δ[n]` to `B × I[n]`, naturally in `B`.
This is the external-product formula used in Riehl–Verity, *Elements of
∞-Category Theory*, Proposition E.2.2(ii), citing Joyal–Tierney §2.11.
-/

public section

open CategoryTheory Functor MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

private def columnSimplexEquiv (n : ℕ) (A : SSet.{u}) (m : SimplexCategory) :
    ((horizontalColumnFunctor n).obj (coherentNerve.obj A)).obj (op m) ≃
      ((ihom (ordinalGroupoidNerve.obj ⦋n⦌)).obj A).obj (op m) :=
  let K := ordinalGroupoidNerve.{u}.obj ⦋n⦌
  (coherentNerveSimplexEquiv A m ⦋n⦌).trans
    (((β_ (SSet.stdSimplex.obj m) K).homCongr (Iso.refl A)).trans
      (((ihom.adjunction K).homEquiv _ _).trans SSet.yonedaEquiv))

private theorem columnSimplexEquiv_apply (n : ℕ) (A : SSet.{u}) (m : SimplexCategory)
    (x : ((horizontalColumnFunctor n).obj (coherentNerve.obj A)).obj (op m)) :
    columnSimplexEquiv n A m x =
      SSet.yonedaEquiv (curry ((β_ (SSet.stdSimplex.obj m) (ordinalGroupoidNerve.obj ⦋n⦌)).inv ≫
        coherentNerveSimplexEquiv A m ⦋n⦌ x)) := by
  simp only [columnSimplexEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom,
    Category.comp_id]
  rfl

private def columnObjIso (n : ℕ) (A : SSet.{u}) :
    (horizontalColumnFunctor n).obj (coherentNerve.obj A) ≅
      (ihom (ordinalGroupoidNerve.obj ⦋n⦌)).obj A :=
  NatIso.ofComponents (fun m ↦ (columnSimplexEquiv n A m.unop).toIso) (fun {m m'} θ ↦ by
    apply ConcreteCategory.hom_ext
    intro x
    change columnSimplexEquiv n A m'.unop
        (((coherentNerve.obj A).map θ.unop.op).app (op ⦋n⦌) x) =
      ((ihom (ordinalGroupoidNerve.obj ⦋n⦌)).obj A).map θ.unop.op
        (columnSimplexEquiv n A m.unop x)
    rw [columnSimplexEquiv_apply, columnSimplexEquiv_apply, coherentNerveSimplexEquiv_horizontal,
      SSet.yonedaEquiv_naturality, ← curry_natural_left, ← Category.assoc,
      ← BraidedCategory.braiding_inv_naturality_right, Category.assoc])

/-- The horizontal column of the coherent nerve in vertical degree `n` is the
exponential functor by the ordinal-groupoid nerve `I[n]`. -/
def coherentNerveHorizontalColumnIso (n : ℕ) :
    coherentNerve.{u} ⋙ horizontalColumnFunctor.{u} n ≅ ihom (ordinalGroupoidNerve.{u}.obj ⦋n⦌) :=
  NatIso.ofComponents (columnObjIso n) (fun {A B} f ↦ by
    ext m x
    change columnSimplexEquiv n B m.unop
        (((coherentNerve.map f).app m).app (op ⦋n⦌) x) =
      ((ihom (ordinalGroupoidNerve.obj ⦋n⦌)).map f).app m (columnSimplexEquiv n A m.unop x)
    rw [columnSimplexEquiv_apply, columnSimplexEquiv_apply, coherentNerveSimplexEquiv_map,
      ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc])

/-- The column comparison in each horizontal degree swaps the two weights,
curries and applies simplicial Yoneda. -/
theorem coherentNerveHorizontalColumnIso_hom_app_apply (n : ℕ) (A : SSet.{u}) (m : SimplexCategory)
    (x : ((horizontalColumnFunctor n).obj (coherentNerve.obj A)).obj (op m)) :
    ((coherentNerveHorizontalColumnIso n).hom.app A).app (op m) x =
      SSet.yonedaEquiv (curry ((β_ (SSet.stdSimplex.obj m) (ordinalGroupoidNerve.obj ⦋n⦌)).inv ≫
        coherentNerveSimplexEquiv A m ⦋n⦌ x)) :=
  columnSimplexEquiv_apply n A m x

/-- Realizing the external product with the vertical standard simplex `Δ[n]`
is naturally product with the ordinal-groupoid nerve `I[n]`. -/
noncomputable def coherentNerveRealizationExternalStandardSimplexIso (n : ℕ) :
    externalStandardSimplex.{u} n ⋙ coherentNerveRealization ≅
      tensorRight (ordinalGroupoidNerve.{u}.obj ⦋n⦌) :=
  (((verticalSimplexAdjunction.{u} n).comp coherentNerveAdjunction).ofNatIsoRight
    (coherentNerveHorizontalColumnIso n)).leftAdjointUniq
      (ihom.adjunction (ordinalGroupoidNerve.obj ⦋n⦌)) ≪≫
    BraidedCategory.tensorLeftIsoTensorRight (ordinalGroupoidNerve.obj ⦋n⦌)

/-- The realization comparison is the left-adjoint comparison followed by the
symmetry of the two factors. -/
theorem coherentNerveRealizationExternalStandardSimplexIso_eq (n : ℕ) :
    coherentNerveRealizationExternalStandardSimplexIso.{u} n =
      (((verticalSimplexAdjunction.{u} n).comp coherentNerveAdjunction).ofNatIsoRight
        (coherentNerveHorizontalColumnIso n)).leftAdjointUniq
          (ihom.adjunction (ordinalGroupoidNerve.obj ⦋n⦌)) ≪≫
        BraidedCategory.tensorLeftIsoTensorRight (ordinalGroupoidNerve.obj ⦋n⦌) := by
  unfold coherentNerveRealizationExternalStandardSimplexIso
  rfl

-- Realize the external product of walking arrows with vertical degree one.
noncomputable example :
    coherentNerveRealization.obj ((externalStandardSimplex.{0} 1).obj Δ[1]) ≅
      (Δ[1] : SSet.{0}) ⊗ ordinalGroupoidNerve.obj ⦋1⦌ :=
  (coherentNerveRealizationExternalStandardSimplexIso 1).app _

end LeanFormalizations.CompleteSegalSpaces
