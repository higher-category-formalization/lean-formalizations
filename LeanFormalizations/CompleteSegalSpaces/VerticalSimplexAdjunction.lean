module

public import LeanFormalizations.CompleteSegalSpaces.RowZeroAdjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# External product with a vertical standard simplex

The simplicial Yoneda lemma identifies maps out of a copower of a standard
simplex with functions into the corresponding simplices of the target.
Applying this in each horizontal degree gives the evaluation adjunction for
the external product in the proof of Riehl–Verity, *Elements of ∞-Category
Theory*, Proposition E.2.2(ii).
-/

@[expose] public section

open CategoryTheory Functor MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- The copower of the standard `n`-simplex by a type. -/
abbrev verticalSimplexCopower (n : ℕ) : Type u ⥤ SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ) ⋙ tensorRight (Δ[n] : SSet.{u})

/-- External product by a standard simplex in the vertical direction.
Its bidegree `(m,d)` at `B` is `B_m × Δ[n]_d`. -/
abbrev externalStandardSimplex (n : ℕ) : SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  (whiskeringRight SimplexCategoryᵒᵖ (Type u) SSet.{u}).obj (verticalSimplexCopower n)

/-- Take the horizontal simplicial set of vertical `n`-simplices in each level. -/
abbrev horizontalColumnFunctor (n : ℕ) : SimplicialObject SSet.{u} ⥤ SSet.{u} :=
  (whiskeringRight SimplexCategoryᵒᵖ SSet.{u} (Type u)).obj
    ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌))

set_option backward.isDefEq.respectTransparency false in
-- The copower evaluates degreewise to a product with a constant type.
private def verticalSimplexCopowerAdjunction (n : ℕ) :
    verticalSimplexCopower n ⊣ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌) where
  unit :=
    { app X := ↾fun x ↦ (x, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
      naturality := by
        intro X Y f
        ext x
        rfl }
  counit :=
    { app A :=
        { app d := ↾fun x ↦ ((SSet.yonedaEquiv (n := ⦋n⦌)).symm x.1).app d x.2
          naturality := by
            intro d e θ
            ext x
            exact ConcreteCategory.congr_hom
              (((SSet.yonedaEquiv (n := ⦋n⦌)).symm x.1).naturality θ) x.2 }
      naturality := by
        intro A B f
        ext d x
        change ((SSet.yonedaEquiv (n := ⦋n⦌)).symm (f.app (op ⦋n⦌) x.1)).app d x.2 =
          f.app d (((SSet.yonedaEquiv (n := ⦋n⦌)).symm x.1).app d x.2)
        rw [← SSet.yonedaEquiv_symm_comp]
        rfl }
  left_triangle_components X := by
    ext d x
    change X × (Δ[n] : SSet.{u}).obj d at x
    change ((SSet.yonedaEquiv (X := (verticalSimplexCopower n).obj X) (n := ⦋n⦌)).symm
      (x.1, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))).app (op d.unop) x.2 = x
    rw [SSet.yonedaEquiv_symm_app]
    apply Prod.ext
    · rfl
    · have h := ConcreteCategory.congr_hom
        (congrArg (fun f : (Δ[n] : SSet.{u}) ⟶ Δ[n] ↦ f.app (op d.unop))
          (SSet.yonedaEquiv.symm_apply_apply (𝟙 (Δ[n] : SSet.{u})))) x.2
      rw [SSet.yonedaEquiv_symm_app] at h
      exact h
  right_triangle_components A := by
    ext x
    exact SSet.yonedaEquiv_symm_app_id x

/-- External product with the vertical standard simplex is left adjoint to taking
the corresponding horizontal column. -/
@[no_expose]
def verticalSimplexAdjunction (n : ℕ) :
    externalStandardSimplex.{u} n ⊣ horizontalColumnFunctor.{u} n :=
  (verticalSimplexCopowerAdjunction n).whiskerRight SimplexCategoryᵒᵖ

/-- The counit evaluates the Yoneda representative of the simplex in the first factor. -/
theorem verticalSimplexAdjunction_counit_app_apply (n : ℕ)
    (X : SimplicialObject SSet.{u}) (m d : SimplexCategoryᵒᵖ)
    (a : (X.obj m).obj (op ⦋n⦌)) (v : (Δ[n] : SSet.{u}).obj d) :
    (((verticalSimplexAdjunction n).counit.app X).app m).app d (a, v) =
      ((SSet.yonedaEquiv (n := ⦋n⦌)).symm a).app d v := by
  unfold verticalSimplexAdjunction
  rw [Adjunction.whiskerRight_counit_app_app]
  rfl

/-- In vertical degree zero, the external-product left adjoint agrees with vertical
discreteness. Both right adjoints are the zero-row functor. -/
@[no_expose]
def externalStandardSimplexZeroIso : externalStandardSimplex.{u} 0 ≅ verticallyDiscrete.{u} :=
  (verticalSimplexAdjunction 0).leftAdjointUniq verticallyDiscreteAdjRowZero

/-- Transposition through the degree-zero external product isomorphism agrees
with the vertically discrete adjunction. -/
theorem externalStandardSimplexZeroIso_homEquiv (B : SSet.{u}) (Y : SimplicialObject SSet.{u})
    (f : verticallyDiscrete.obj B ⟶ Y) :
    (verticalSimplexAdjunction 0).homEquiv B Y (externalStandardSimplexZeroIso.hom.app B ≫ f) =
      verticallyDiscreteAdjRowZero.homEquiv B Y f := by
  rw [Adjunction.homEquiv_naturality_right, externalStandardSimplexZeroIso,
    Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]

/-- The degree-zero external product comparison discards the unique vertical simplex. -/
theorem externalStandardSimplexZeroIso_hom_app_apply (B : SSet.{u}) (m d : SimplexCategoryᵒᵖ)
    (x : B.obj m) (t : (Δ[0] : SSet.{u}).obj d) :
    (((externalStandardSimplexZeroIso.hom.app B).app m).app d) (x, t) = x := by
  have h := Adjunction.leftAdjointUniq_hom_app_counit (verticalSimplexAdjunction 0)
    verticallyDiscreteAdjRowZero (verticallyDiscrete.obj B)
  change externalStandardSimplexZeroIso.hom.app B ≫
    verticallyDiscreteAdjRowZero.counit.app (verticallyDiscrete.obj B) =
      (verticalSimplexAdjunction 0).counit.app (verticallyDiscrete.obj B) at h
  have hCounit : verticallyDiscreteAdjRowZero.counit.app (verticallyDiscrete.obj B) =
      𝟙 (verticallyDiscrete.obj B) := by
    ext a b
    rw [verticallyDiscreteAdjRowZero_counit_app]
    rfl
  rw [hCounit, Category.comp_id] at h
  rw [h, verticalSimplexAdjunction_counit_app_apply, SSet.yonedaEquiv_symm_zero]
  rfl

-- The external product of walking arrows has both factors in bidegree (1,1).
example : (((externalStandardSimplex.{0} 1).obj Δ[1]).obj (op ⦋1⦌)).obj (op ⦋1⦌) =
    ((Δ[1] : SSet.{0}).obj (op ⦋1⦌) × (Δ[1] : SSet.{0}).obj (op ⦋1⦌)) :=
  rfl

end LeanFormalizations.CompleteSegalSpaces
