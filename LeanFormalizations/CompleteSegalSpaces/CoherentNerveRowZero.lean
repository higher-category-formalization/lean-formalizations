module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerve
public import LeanFormalizations.CompleteSegalSpaces.RowZeroAdjunction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.HomCongr

/-!
# The zero row of the bisimplicial nerve

In vertical degree zero the ordinal groupoid is terminal. Removing that
factor from the bidegree formula gives simplicial Yoneda. In particular, the
two ambient functors underlying Riehl–Verity, *Elements of ∞-Category
Theory*, Proposition E.2.2(i)–(ii), compose to the identity up to natural
isomorphism in this direction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Functor MonoidalCategory Opposite
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- The ordinal-groupoid weight in degree zero is a terminal simplicial set. -/
def ordinalGroupoidNerveZeroIsTerminal : IsTerminal (ordinalGroupoidNerve.{u}.obj ⦋0⦌) := by
  have uniqueDegree (n : SimplexCategoryᵒᵖ) : Unique ((ordinalGroupoidNerve.{u}.obj ⦋0⦌).obj n) :=
    (Codiscrete.equivFunctorToCodiscrete (C := Fin (n.unop.len + 1))
      (A := ULift.{u} (Fin 1))).symm.unique
  refine IsTerminal.ofUniqueHom (fun A ↦ ?_) (fun A f ↦ ?_)
  · refine { app := fun n ↦ ↾fun _ ↦ (uniqueDegree n).default, naturality := ?_ }
    intro n m h
    ext x
    exact ((uniqueDegree m).uniq _).trans ((uniqueDegree m).uniq _).symm
  · ext n x
    exact ((uniqueDegree n).uniq _).trans ((uniqueDegree n).uniq _).symm

private def zeroWeightIso (m : SimplexCategory) :
    SSet.stdSimplex.{u}.obj m ⊗ ordinalGroupoidNerve.obj ⦋0⦌ ≅ SSet.stdSimplex.obj m where
  hom := fst _ _
  inv := lift (𝟙 _) (ordinalGroupoidNerveZeroIsTerminal.from _)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact ordinalGroupoidNerveZeroIsTerminal.hom_ext _ _
  inv_hom_id := by simp

private theorem zeroWeightIso_naturality {m m' : SimplexCategory} (θ : m' ⟶ m) :
    (zeroWeightIso.{u} m').inv ≫ (SSet.stdSimplex.map θ ▷ ordinalGroupoidNerve.obj ⦋0⦌) =
      SSet.stdSimplex.map θ ≫ (zeroWeightIso m).inv := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [zeroWeightIso]
  · exact ordinalGroupoidNerveZeroIsTerminal.hom_ext _ _

private def nerveRowSimplexEquiv (A : SSet.{u}) (m : SimplexCategory) :
    (rowZero.obj (coherentNerve.obj A)).obj (op m) ≃ A.obj (op m) :=
  (coherentNerveSimplexEquiv A m ⦋0⦌).trans
    (((zeroWeightIso m).homCongr (Iso.refl A)).trans SSet.yonedaEquiv)

private theorem nerveRowSimplexEquiv_apply (A : SSet.{u}) (m : SimplexCategory)
    (x : (rowZero.obj (coherentNerve.obj A)).obj (op m)) :
    nerveRowSimplexEquiv A m x =
      SSet.yonedaEquiv ((zeroWeightIso m).inv ≫ coherentNerveSimplexEquiv A m ⦋0⦌ x) := by
  simp [nerveRowSimplexEquiv, Iso.homCongr]

private def nerveRowObjIso (A : SSet.{u}) : rowZero.obj (coherentNerve.obj A) ≅ A :=
  NatIso.ofComponents (fun m ↦ (nerveRowSimplexEquiv A m.unop).toIso) fun {_ _} θ ↦ by
    apply ConcreteCategory.hom_ext
    intro x
    change nerveRowSimplexEquiv A _ (((coherentNerve.obj A).map θ.unop.op).app (op ⦋0⦌) x) =
      A.map θ.unop.op (nerveRowSimplexEquiv A _ x)
    rw [nerveRowSimplexEquiv_apply, nerveRowSimplexEquiv_apply,
      coherentNerveSimplexEquiv_horizontal, SSet.yonedaEquiv_naturality]
    rw [← Category.assoc, zeroWeightIso_naturality, Category.assoc]

/-- Taking the zero row of the coherent nerve naturally recovers the input simplicial set. -/
@[no_expose]
def coherentNerveCompRowZeroIso : coherentNerve.{u} ⋙ rowZero.{u} ≅ 𝟭 SSet.{u} :=
  NatIso.ofComponents nerveRowObjIso (fun {A B} f ↦ by
    ext m x
    change nerveRowSimplexEquiv B m.unop
        (((coherentNerve.map f).app m).app (op ⦋0⦌) x) =
      f.app m (nerveRowSimplexEquiv A m.unop x)
    rw [nerveRowSimplexEquiv_apply, nerveRowSimplexEquiv_apply, coherentNerveSimplexEquiv_map,
      ← Category.assoc, SSet.yonedaEquiv_comp])

/-- Recovery evaluates the underlying map on the standard simplex with its unique
map to the vertical weight. -/
theorem coherentNerveCompRowZeroIso_hom_app_apply (A : SSet.{u}) (m : SimplexCategory)
    (x : (rowZero.obj (coherentNerve.obj A)).obj (op m)) :
    ((coherentNerveCompRowZeroIso.hom.app A).app (op m)) x =
      SSet.yonedaEquiv (lift (𝟙 (SSet.stdSimplex.obj m))
        (ordinalGroupoidNerveZeroIsTerminal.from _) ≫ coherentNerveSimplexEquiv A m ⦋0⦌ x) :=
  nerveRowSimplexEquiv_apply A m x

-- Recovery is compatible with the inclusions of both vertices in the walking arrow.
example (v : Fin 2) :
    let i : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.const _ _ v)
    (coherentNerve ⋙ rowZero).map i ≫ coherentNerveCompRowZeroIso.hom.app Δ[1] =
      coherentNerveCompRowZeroIso.hom.app Δ[0] ≫ i := by
  intro i
  exact coherentNerveCompRowZeroIso.hom.naturality i

end LeanFormalizations.CompleteSegalSpaces
