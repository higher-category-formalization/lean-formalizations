module

public import LeanFormalizations.Quasicategories.KappaLeftExact
public import LeanFormalizations.Quasicategories.RightExactInitialVertices

/-!
# Composition and final vertices for κ-left exact maps

Simplicial opposition transfers composition, simplicial isomorphisms,
and preservation of initial vertices from κ-right exactness to κ-left
exactness. These are the duals of HTT Proposition 5.3.2.4(1), its
simplicial isomorphism case in (2), and Lemma 5.3.2.7, as in Remark 5.3.2.10.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

/-- The composition of two `κ`-left exact maps is `κ`-left exact. -/
theorem IsKappaLeftExact.comp {C D E : SSet.{u}} {κ : Cardinal.{v}} {f : C ⟶ D} {g : D ⟶ E}
    (hf : IsKappaLeftExact f κ) (hg : IsKappaLeftExact g κ) : IsKappaLeftExact (f ≫ g) κ := by
  apply (isKappaLeftExact_iff_op_rightExact (f ≫ g)).2
  rw [Functor.map_comp]
  exact ((isKappaLeftExact_iff_op_rightExact f).1 hf).comp
    ((isKappaLeftExact_iff_op_rightExact g).1 hg)

/-- A simplicial isomorphism between quasicategories is `κ`-left exact. -/
theorem isKappaLeftExact_of_isIso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (f : C ⟶ D) [IsIso f] : IsKappaLeftExact f κ := by
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op_rightExact f).2
    (isKappaRightExact_of_isIso hκ (opFunctor.map f))

/-- A `κ`-left exact map preserves final vertices. -/
theorem IsKappaLeftExact.isFinal_image {C D : SSet.{u}} {f : C ⟶ D} {κ : Cardinal.{v}}
    (hf : IsKappaLeftExact f κ) {x : C _⦋0⦌} (hx : IsFinal C x) :
    IsFinal D (f.app (op ⦋0⦌) x) := by
  have hx' : IsInitial C.op (opObjEquiv.symm x) := hx.map_iso (opFunctorCompOpFunctorIso.app C).symm
  have hy := ((isKappaLeftExact_iff_op_rightExact f).1 hf).isInitial_image hx'
  exact IsFinal.map_iso hy (opFunctorCompOpFunctorIso.app D)

end LeanFormalizations.Quasicategories
