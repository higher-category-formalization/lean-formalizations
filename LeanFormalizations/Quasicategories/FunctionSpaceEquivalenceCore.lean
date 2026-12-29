module

public import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity
public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Pointwise equivalence cores of function spaces

Cisinski, *Higher Categories and Homotopical Algebra*, Corollary 3.5.12
(first equality). The actual equivalence core of a simplicial internal Hom
is the intersection of the preimages of the target's core under vertex
evaluation. This is an equality in the lattice of subcomplexes, not just
the edgewise isomorphism criterion.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- A simplex of the internal Hom into a quasicategory belongs to its
equivalence core precisely when all its vertex evaluations do. -/
theorem equivalenceCore_ihom_eq_iInf_evaluation_preimage (A X : SSet.{u}) [X.Quasicategory] :
    equivalenceCore ((ihom A).obj X) =
      ⨅ a : A _⦋0⦌, (equivalenceCore X).preimage (PointwiseIsomorphisms.evaluation A X a) := by
  ext n σ
  simp only [Subfunctor.iInf_obj, Set.mem_iInter, Subcomplex.preimage_obj, Set.mem_preimage]
  let F := (ihom A).obj X
  let ev := PointwiseIsomorphisms.evaluation A X
  change (∀ θ : ⦋1⦌ ⟶ n.unop, Nonempty (Edge.mk' (F.map θ.op σ)).InvStruct) ↔
    ∀ a : A _⦋0⦌, ∀ θ : ⦋1⦌ ⟶ n.unop,
      Nonempty (Edge.mk' (X.map θ.op ((ev a).app n σ))).InvStruct
  have hIso {V : SSet.{u}} [V.Quasicategory] {v w : V _⦋0⦌} (e : V.Edge v w) :
      Nonempty (Edge.mk' e.edge).InvStruct ↔ IsIso (HomotopyCategory.homMk e) :=
    edge_mem_equivalenceCore_iff.symm.trans (edge_mem_equivalenceCore_iff_isIso_homMk e)
  have hEdge (a : A _⦋0⦌) (θ : ⦋1⦌ ⟶ n.unop) :
      ((Edge.mk' (F.map θ.op σ)).map (ev a)).edge = X.map θ.op ((ev a).app n σ) :=
    NatTrans.naturality_apply (ev a) θ.op σ
  constructor
  · intro h a θ
    let e := Edge.mk' (F.map θ.op σ)
    have hEval := (PointwiseIsomorphisms.isIso_homMk_iff e).1 ((hIso e).1 (h θ)) a
    rw [← hEdge a θ]
    exact (hIso (e.map (ev a))).2 hEval
  · intro h θ
    let e := Edge.mk' (F.map θ.op σ)
    apply (hIso e).2
    apply (PointwiseIsomorphisms.isIso_homMk_iff e).2
    intro a
    apply (hIso (e.map (ev a))).1
    rw [show (e.map (ev a)).edge = _ from hEdge a θ]
    exact h a θ

end LeanFormalizations.Quasicategories
