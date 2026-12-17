module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Diagrams in subposet nerves

A diagram in a poset nerve factors through the nerve of a vertex subset when
all its vertices belong to that subset. In HTT Example 5.3.1.8 the subset is
the downset of an upper bound of the vertices.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {P : Type u} [PartialOrder P]

/-- The map of nerves induced by inclusion of a vertex subset with its inherited order. -/
def nerveSubsetInclusion (S : Set P) : nerve (↥S) ⟶ nerve P :=
  nerveMap ((show Monotone (Subtype.val : ↥S → P) from fun _ _ h ↦ h).functor)

/-- On vertices of a simplex the subset inclusion forgets the membership proof. -/
@[simp]
theorem nerveSubsetInclusion_app_obj (S : Set P) {d : SimplexCategoryᵒᵖ}
    (x : (nerve (↥S)).obj d) (i : Fin (d.unop.len + 1)) :
    ((nerveSubsetInclusion S).app d x).obj i = (x.obj i).val := by
  unfold nerveSubsetInclusion
  rfl

instance (S : Set P) : Mono (nerveSubsetInclusion S) :=
  (NatTrans.mono_iff_mono_app _).2 fun d ↦ (CategoryTheory.mono_iff_injective _).2
    fun _ _ h ↦ ComposableArrows.ext (fun i ↦ Subtype.ext
      (congrArg (fun s : (nerve P).obj d ↦ s.obj i) h)) (fun _ _ ↦ Subsingleton.elim _ _)

/-- A diagram whose vertices belong to a subset factors through the nerve of that subset. -/
theorem exists_lift_nerveSubset {K : SSet.{u}} (S : Set P) (f : K ⟶ nerve P)
    (h : ∀ x : K _⦋0⦌, (f.app (op ⦋0⦌) x).obj 0 ∈ S) :
    ∃ g : K ⟶ nerve (↥S), g ≫ nerveSubsetInclusion S = f := by
  have hImage (d : SimplexCategoryᵒᵖ) (x : K.obj d) (i : Fin (d.unop.len + 1)) :
      (f.app d x).obj i ∈ S := by
    let t := SimplexCategory.const ⦋0⦌ d.unop i
    have w := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) (f.naturality t.op) x
    have e := congrArg (fun s : (nerve P) _⦋0⦌ ↦ s.obj 0) w
    change (f.app (op ⦋0⦌) (K.map t.op x)).obj 0 = (f.app d x).obj i at e
    rw [← e]
    exact h (K.map t.op x)
  let simplex (d : SimplexCategoryᵒᵖ) (x : K.obj d) :
      ComposableArrows (↥S) d.unop.len := by
    let liftVertex (i : Fin (d.unop.len + 1)) : ↥S := ⟨(f.app d x).obj i, hImage d x i⟩
    have liftMonotone : Monotone liftVertex :=
      fun _ _ e ↦ leOfHom ((f.app d x).map (homOfLE e))
    exact liftMonotone.functor
  let g : K ⟶ nerve (↥S) :=
    { app d := ↾simplex d
      naturality {d e} a := by
        apply ConcreteCategory.hom_ext
        intro x
        refine ComposableArrows.ext (fun i ↦ Subtype.ext ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        exact congrArg (fun s : (nerve P).obj e ↦ s.obj i)
          (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) (f.naturality a) x) }
  refine ⟨g, ?_⟩
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

private def lowerEdge : (nerve (Fin 3)) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (show (0 : Fin 3) ≤ 1 by decide))

-- The nonconstant edge 0 → 1 in the three-element chain factors through [0, 1].
example : ∃ g : (Δ[1] : SSet.{0}) ⟶ nerve (↥(Set.Iic (1 : Fin 3))),
    g ≫ nerveSubsetInclusion _ = (SSet.yonedaEquiv (X := nerve (Fin 3))).symm lowerEdge := by
  refine exists_lift_nerveSubset _ _ ?_
  intro x
  rw [SSet.yonedaEquiv_symm_app]
  change lowerEdge.obj ((SSet.stdSimplex.objEquiv x).toOrderHom 0) ≤ (1 : Fin 3)
  have h (i : Fin 2) : lowerEdge.obj i ≤ (1 : Fin 3) := by
    fin_cases i <;> decide
  exact h _

end LeanFormalizations.Quasicategories
