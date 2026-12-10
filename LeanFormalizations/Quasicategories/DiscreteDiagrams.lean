module

public import LeanFormalizations.Quasicategories.CardinalSmallness

/-!
# Discrete simplicial diagrams

The constant simplicial set on a type is the shape of a discrete diagram.
Its nondegenerate simplices are the elements of that type, and a map from it
to a simplicial set is a family of vertices. These are the shapes used for
the discrete diagrams in HTT Example 5.3.1.8.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

/-- The nondegenerate simplices of the constant simplicial set are its vertices. -/
def constNonDegenerateEquiv (A : Type u) :
    SSet.N ((SimplicialObject.const (Type u)).obj A) ≃ A where
  toFun x := x.simplex
  invFun a := SSet.N.mk (n := 0) a (by simp)
  left_inv := by
    intro x
    obtain ⟨n, x, rfl⟩ := x.mk_surjective
    cases n with
    | zero => rfl
    | succ n =>
      exact False.elim (x.property (SSet.σ_mem_degenerate ((SimplicialObject.const (Type u)).obj A) (n := n) 0 x.val))
  right_inv _ := rfl

/-- The constant simplicial set on a type is `κ`-small exactly when the type has
cardinality strictly less than `κ`. -/
theorem isKappaSmall_const_iff (A : Type u) (κ : Cardinal.{v}) :
    IsKappaSmall ((SimplicialObject.const (Type u)).obj A) κ ↔ HasCardinalLT A κ :=
  hasCardinalLT_iff_of_equiv (constNonDegenerateEquiv A) κ

/-- A simplicial map out of a constant simplicial set is determined by a family
of vertices of its target. -/
def constHomEquiv (A : Type u) (X : SSet.{u}) : ((SimplicialObject.const (Type u)).obj A ⟶ X) ≃ (A → X _⦋0⦌) where
  toFun f := f.app (op ⦋0⦌)
  invFun f :=
    { app n := ↾fun a ↦ X.map (SimplexCategory.isTerminalZero.from n.unop).op (f a)
      naturality {m n} g := by
        apply ConcreteCategory.hom_ext
        intro a
        change X.map (SimplexCategory.isTerminalZero.from n.unop).op (f a) =
          X.map g (X.map (SimplexCategory.isTerminalZero.from m.unop).op (f a))
        have h : (SimplexCategory.isTerminalZero.from m.unop).op ≫ g =
            (SimplexCategory.isTerminalZero.from n.unop).op := by
          apply Quiver.Hom.unop_inj
          exact SimplexCategory.isTerminalZero.hom_ext _ _
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, h] }
  left_inv := by
    intro f
    ext n a
    exact (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (f.naturality (SimplexCategory.isTerminalZero.from n.unop).op) a).symm
  right_inv := by
    intro f
    funext a
    change X.map (SimplexCategory.isTerminalZero.from ⦋0⦌).op (f a) = f a
    have h : SimplexCategory.isTerminalZero.from ⦋0⦌ = 𝟙 ⦋0⦌ :=
      SimplexCategory.isTerminalZero.hom_ext _ _
    rw [h, op_id, X.map_id]
    rfl

example : ∃ f : (SimplicialObject.const (Type 0)).obj (Fin 2) ⟶ (Δ[1] : SSet.{0}),
    f.app (op ⦋0⦌) (0 : Fin 2) ≠ f.app (op ⦋0⦌) (1 : Fin 2) := by
  let e := constHomEquiv (Fin 2) (Δ[1] : SSet.{0})
  refine ⟨e.symm SSet.stdSimplex.obj₀Equiv.symm, ?_⟩
  change (e (e.symm SSet.stdSimplex.obj₀Equiv.symm)) 0 ≠
    (e (e.symm SSet.stdSimplex.obj₀Equiv.symm)) 1
  rw [e.apply_symm_apply]
  exact SSet.stdSimplex.obj₀Equiv.symm.injective.ne (by decide)

end LeanFormalizations.Quasicategories
