module

public import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

import LeanFormalizations.InfinityCosmos.QuasicategoryProducts
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Conical limits in quasicategories

The simplicial representable out of a quasicategory is the ambient exponent
functor restricted along the inclusion. Exponentiation is right adjoint, so
it preserves the limiting cones preserved by the inclusion. This verifies
the conical limit condition of Riehl–Verity, *Elements of ∞-Category Theory*,
Proposition A.5.3, for the limits inherited in Proposition 1.2.10.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalClosed Opposite SimplicialCategory

universe u v w

set_option backward.isDefEq.respectTransparency false in
/-- Mathlib's native simplicial composition agrees with composition of
cartesian internal homs, as seen by uncurrying to evaluation. -/
theorem SSet.eComp_eq_monoidalClosed_comp (X Y Z : SSet.{u}) :
    eComp SSet.{u} X Y Z = MonoidalClosed.comp X Y Z := by
  apply (uncurry_injective (A := X))
  rw [MonoidalClosed.comp_eq, uncurry_curry]
  ext n x
  rcases x with ⟨a, f, g⟩
  rfl

namespace SSet.QCat

/-- The native simplicial representable is the ambient internal hom restricted
along the full-subcategory inclusion. -/
noncomputable def sHomFunctorIso (A : SSet.QCat.{u}) :
    (sHomFunctor (C := SSet.QCat.{u})).obj (op A) ≅
      ObjectProperty.ι SSet.Quasicategory ⋙ ihom A.obj := by
  refine NatIso.ofComponents (fun _ ↦ Iso.refl _) ?_
  intro B D f
  simp only [Iso.refl_hom]
  ext n φ
  apply Functor.functorHom_ext
  intro d α
  ext x
  rfl

/-- Every simplicial representable preserves the limits that the inclusion
of quasicategories into simplicial sets preserves. -/
theorem preservesLimit_sHomFunctor {J : Type v} [Category.{w} J]
    (D : J ⥤ SSet.QCat.{u}) [PreservesLimit D (ObjectProperty.ι SSet.Quasicategory)]
    (A : SSet.QCat.{u}) :
    PreservesLimit D ((sHomFunctor (C := SSet.QCat.{u})).obj (op A)) :=
  preservesLimit_of_natIso D (sHomFunctorIso A).symm

-- The conical product of two walking arrows can be tested by the simplicial
-- representable out of the walking arrow itself.
example : PreservesLimit (Discrete.functor
    (fun _ : Fin 2 ↦ (⟨nerve (Fin 2), inferInstance⟩ : SSet.QCat.{0})))
    ((sHomFunctor (C := SSet.QCat.{0})).obj
      (op (⟨nerve (Fin 2), inferInstance⟩ : SSet.QCat.{0}))) :=
  preservesLimit_sHomFunctor _ _

end SSet.QCat
