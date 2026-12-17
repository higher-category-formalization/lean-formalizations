module

public import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Maps into a codiscrete nerve

A map into the nerve of a codiscrete category is specified by its values
on vertices. This generalizes the coherent-interval vertex equivalence in
`LeanFormalizations.Quasicategories.Isofibrations` and uses
[Mathlib's codiscrete nerve](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/NerveCodiscrete.lean)
by Arnoud van der Leer (Apache-2.0).
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace SSet

/-- Maps into a codiscrete nerve are determined by their vertex assignments.
The inverse sends a simplex to the unique chain of arrows with its assigned vertices. -/
@[expose]
def codiscreteNerveHomEquivVertices (X : SSet.{u}) (D : Type u) :
    (X ⟶ nerve (Codiscrete D)) ≃ (X _⦋0⦌ → Codiscrete D) where
  toFun f x := (f.app (op ⦋0⦌) x).obj 0
  invFun vertices :=
    { app d := ↾fun x ↦ Codiscrete.functor (fun j ↦
        (vertices (X.map (SimplexCategory.const ⦋0⦌ d.unop j).op x)).as)
      naturality {d e} h := by
        apply ConcreteCategory.hom_ext
        intro x
        refine CategoryTheory.Functor.ext ?_ ?_
        · intro j
          change vertices (X.map (SimplexCategory.const ⦋0⦌ e.unop j).op (X.map h.unop.op x)) =
            vertices (X.map (SimplexCategory.const ⦋0⦌ d.unop (h.unop.toOrderHom j)).op x)
          rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp, SimplexCategory.const_comp]
        · intros
          apply Subsingleton.elim }
  left_inv f := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro j
      exact congrArg (fun s : nerve (Codiscrete D) _⦋0⦌ ↦ s.obj 0)
        (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ d.unop j).op) x)
    · intros
      apply Subsingleton.elim
  right_inv vertices := by
    funext x
    change vertices (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = vertices x
    simp

/-- Vertex evaluation into a codiscrete nerve commutes with precomposition. -/
theorem codiscreteNerveHomEquivVertices_comp_apply {X Y : SSet.{u}} {D : Type u}
    (i : X ⟶ Y) (f : Y ⟶ nerve (Codiscrete D)) (x : X _⦋0⦌) :
    codiscreteNerveHomEquivVertices X D (i ≫ f) x =
      codiscreteNerveHomEquivVertices Y D f (i.app (op ⦋0⦌) x) := rfl

end SSet
