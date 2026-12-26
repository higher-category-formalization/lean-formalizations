module

public import RiehlVerity.InfinityCosmos.CartesianClosed
public import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryEquivalence
public import Mathlib.CategoryTheory.IsoCat

/-!
# Exponential hom isomorphisms in the homotopy 2-category

Riehl–Verity, *Elements of ∞-Category Theory*, Proposition 1.4.5(ii)
([author PDF](https://math.jhu.edu/~eriehl/elements.pdf#page=49)).
Applying the homotopy category functor to enriched transposition gives strict
isomorphisms between the native hom-categories in both orders of transposition.

We use these Mathlib APIs.

* Fernando Chu (copyright (c) 2026) constructs the [strict inverse and its functor equalities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/IsoCat.lean#L140-L160).
* Yury Kudryashov (copyright (c) 2019) [bundles functors as morphisms in `Cat`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Cat.lean#L68-L89).
* Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro and
  Emily Riehl) give the [homotopy category functor and its action on vertices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L598-L613).
* Joël Riou (copyright (c) 2024) [identifies ordinary morphisms with vertices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialCategory/Basic.lean#L63-L66) using the
  [unit-hom equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L79-L94)
  of Joël Riou and Jack McKoen (copyright (c) 2024 Joël Riou).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed
under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched Limits SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The native hom comparison is a strict isomorphism of categories. -/
def homFunctorIso (X Y : C) : Cat.of (of X ⟶ of Y) ≅ SSet.hoFunctor.obj (sHom X Y) := by
  letI : (homFunctor X Y).IsIso := { bijective_obj := homFunctor_obj_bijective X Y }
  let e := (homFunctor X Y).asIsomorphism
  exact
    { hom := (homFunctor X Y).toCatHom
      inv := e.inverse.toCatHom
      hom_inv_id := congrArg Functor.toCatHom e.unit_eq.symm
      inv_hom_id := congrArg Functor.toCatHom e.counit_eq }

/-- The forward functor of the strict isomorphism is the native hom comparison. -/
@[simp]
theorem homFunctorIso_hom (X Y : C) : (homFunctorIso X Y).hom.toFunctor = homFunctor X Y :=
  rfl

/-- A simplicial hom isomorphism induces an isomorphism of native hom-categories. -/
def homIsoOfSimplicialIso {P Q R T : C} (i : sHom P Q ≅ sHom R T) :
    Cat.of (of P ⟶ of Q) ≅ Cat.of (of R ⟶ of T) :=
  homFunctorIso P Q ≪≫ SSet.hoFunctor.mapIso i ≪≫ (homFunctorIso R T).symm

/-- The induced native functor commutes with the hom comparisons. -/
theorem homIsoOfSimplicialIso_hom_comp_homFunctor {P Q R T : C}
    (i : sHom P Q ≅ sHom R T) :
    (homIsoOfSimplicialIso i).hom.toFunctor ⋙ homFunctor R T =
      homFunctor P Q ⋙ SSet.mapHomotopyCategory i.hom := by
  have h : (homIsoOfSimplicialIso i).hom ≫ (homFunctorIso R T).hom =
      (homFunctorIso P Q).hom ≫ SSet.hoFunctor.map i.hom := by
    simp [homIsoOfSimplicialIso]
  simpa only [Cat.comp_eq_comp, homFunctorIso_hom, SSet.hoFunctor_map,
    Functor.toCatHom_toFunctor] using congrArg Cat.Hom.toFunctor h

/-- The induced native functor acts on 1-cells by the equivalence on vertices. -/
theorem homIsoOfSimplicialIso_hom_obj {P Q R T : C}
    (i : sHom P Q ≅ sHom R T) (f : P ⟶ Q) :
    (homIsoOfSimplicialIso i).hom.toFunctor.obj (ofHom f) =
      ofHom (SimplicialExponential.vertexEquiv i f) := by
  apply (homFunctor_obj_bijective R T).injective
  rw [← Functor.comp_obj, homIsoOfSimplicialIso_hom_comp_homFunctor]
  change SSet.HomotopyCategory.mk (i.hom.app _ (homEquiv' P Q f)) =
    SSet.HomotopyCategory.mk (homEquiv' R T (SimplicialExponential.vertexEquiv i f))
  apply congrArg SSet.HomotopyCategory.mk
  have h : eHomEquiv SSet.{v} (SimplicialExponential.vertexEquiv i f) =
      eHomEquiv SSet.{v} f ≫ i.hom := by
    change eHomEquiv SSet.{v} ((eHomEquiv SSet.{v}).symm (𝟙 _ ≫ eHomEquiv SSet.{v} f ≫ i.hom)) = _
    rw [Equiv.apply_symm_apply, Category.id_comp]
  exact (congrArg (sHom R T).unitHomEquiv h).symm

variable [HasBinaryProducts C] {K : InfinityCosmos C} (S : CartesianClosed K)

/-- Transposition with `B` as exponent is a strict isomorphism of native hom-categories. -/
def transposeIso (X B D : C) :
    Cat.of (of (X ⨯ B) ⟶ of D) ≅ Cat.of (of X ⟶ of (S.exponential B D).obj) :=
  homIsoOfSimplicialIso (S.transpose X B D)

/-- Transposition with `X` as exponent uses the same chosen product `X ⨯ B`. -/
def transposeLeftIso (X B D : C) :
    Cat.of (of (X ⨯ B) ⟶ of D) ≅ Cat.of (of B ⟶ of (S.exponential X D).obj) :=
  homIsoOfSimplicialIso (S.transposeLeft X B D)

/-- The right transposition agrees with the induced homotopy category functor
under the native hom comparisons. -/
theorem transposeIso_hom_comp_homFunctor (X B D : C) :
    (transposeIso S X B D).hom.toFunctor ⋙ homFunctor X (S.exponential B D).obj =
      homFunctor (X ⨯ B) D ⋙ SSet.mapHomotopyCategory (S.transpose X B D).hom :=
  homIsoOfSimplicialIso_hom_comp_homFunctor (S.transpose X B D)

/-- The left transposition agrees with the induced homotopy category functor
under the native hom comparisons. -/
theorem transposeLeftIso_hom_comp_homFunctor (X B D : C) :
    (transposeLeftIso S X B D).hom.toFunctor ⋙ homFunctor B (S.exponential X D).obj =
      homFunctor (X ⨯ B) D ⋙ SSet.mapHomotopyCategory (S.transposeLeft X B D).hom :=
  homIsoOfSimplicialIso_hom_comp_homFunctor (S.transposeLeft X B D)

/-- On 1-cells, right transposition is the ordinary transposition obtained at vertices. -/
@[simp]
theorem transposeIso_hom_obj (X B D : C) (f : X ⨯ B ⟶ D) :
    (transposeIso S X B D).hom.toFunctor.obj (ofHom f) =
      ofHom (SimplicialExponential.vertexEquiv (S.transpose X B D) f) :=
  homIsoOfSimplicialIso_hom_obj (S.transpose X B D) f

/-- On 1-cells, left transposition is the ordinary transposition obtained at vertices. -/
@[simp]
theorem transposeLeftIso_hom_obj (X B D : C) (f : X ⨯ B ⟶ D) :
    (transposeLeftIso S X B D).hom.toFunctor.obj (ofHom f) =
      ofHom (SimplicialExponential.vertexEquiv (S.transposeLeft X B D) f) :=
  homIsoOfSimplicialIso_hom_obj (S.transposeLeft X B D) f

end

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory
