module

public import LeanFormalizations.InfinityCosmos.Cotensor
public import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory

import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Cotensors of quasicategories

The cotensor of a quasicategory by an arbitrary simplicial set is its simplicial
exponential. Its comparison is the one induced by evaluation, as in Riehl–Verity,
*Elements of ∞-Category Theory*, (1.2.7) and Proposition 1.2.10.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.InfinityCosmos
noncomputable section


/-- Exponential evaluation transposed so that the simplicial weight is the parameter. -/
def exponentialCotensorEval (K A : SSet.{u}) : K ⟶ sHom ((ihom K).obj A) A :=
  curry ((β_ ((ihom K).obj A) K).hom ≫ (ihom.ev K).app A)

set_option backward.isDefEq.respectTransparency false in
-- Check that the abstract comparison acts by permuting arguments after uncurrying.
private theorem transpose_comp (K X A W : SSet.{u}) (g : W ⟶ sHom X ((ihom K).obj A)) :
    g ≫ cotensorComparison (exponentialCotensorEval K A) X =
    curry (curry (
      (α_ X K W).inv ≫ (β_ X K).hom ▷ W ≫ (α_ K X W).hom ≫ uncurry (uncurry g))) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_curry, uncurry_curry, uncurry_natural_left, cotensorComparison, uncurry_curry]
  rw [uncurry_eq, uncurry_eq (uncurry g), uncurry_eq g]
  ext n triple
  rcases triple with ⟨x, k, w⟩
  change ((exponentialCotensorEval K A).app n k).app n (𝟙 n) ((g.app n w).app n (𝟙 n) x) =
    ((g.app n w).app n (𝟙 n) x).app n (𝟙 n) k
  let T := (ihom K).obj A
  let ev : T ⊗ K ⟶ A := (β_ T K).hom ≫ (ihom.ev K).app A
  let t : T.obj n := (g.app n w).app n (𝟙 n) x
  change ((curry ev).app n k).app n (𝟙 n) t = t.app n (𝟙 n) k
  calc
    _ = ev.app n (t, K.map (𝟙 n) k) := rfl
    _ = t.app n (𝟙 n) k := by
      rw [K.map_id]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- In simplicial sets, transposed exponential evaluation has an invertible cotensor comparison. -/
theorem isIso_exponentialCotensorComparison (K X A : SSet.{u}) :
    IsIso (cotensorComparison (exponentialCotensorEval K A) X) := by
  apply isIso_of_yoneda_map_bijective
  intro W
  let swap : K ⊗ (X ⊗ W) ≅ X ⊗ (K ⊗ W) :=
    ((α_ X K W).symm ≪≫ whiskerRightIso (β_ X K) W ≪≫ α_ K X W).symm
  let equiv : (W ⟶ sHom X ((ihom K).obj A)) ≃ (W ⟶ (ihom K).obj (sHom X A)) :=
    ((ihom.adjunction X).homEquiv _ _).symm.trans
      (((ihom.adjunction K).homEquiv _ _).symm.trans
        ((swap.homCongr (Iso.refl A)).trans
          (((ihom.adjunction X).homEquiv _ _).trans ((ihom.adjunction K).homEquiv _ _))))
  have h : (fun g ↦ g ≫ cotensorComparison (exponentialCotensorEval K A) X) = equiv := by
    funext g
    simpa [equiv, swap, Iso.homCongr, curry, uncurry] using! transpose_comp K X A W g
  rw [h]
  exact equiv.bijective

/-- Exponentiation by a simplicial set gives a cotensor of any quasicategory. -/
def SimplicialCotensor.quasicategory (K : SSet.{u}) (A : SSet.QCat.{u}) :
    SimplicialCotensor K A where
  obj := ⟨(ihom K).obj A.obj, by
    let : SSet.Quasicategory A.obj := A.property
    infer_instance⟩
  eval := exponentialCotensorEval K A.obj
  isIso_comparison X := isIso_exponentialCotensorComparison K X.obj A.obj

/-- The simplicial interval acts as a cotensor weight on the walking arrow. -/
example : SimplicialCotensor (Δ[1] : SSet.{0})
    (⟨nerve (Fin 2), inferInstance⟩ : SSet.QCat.{0}) :=
  SimplicialCotensor.quasicategory _ _

end
end LeanFormalizations.InfinityCosmos
