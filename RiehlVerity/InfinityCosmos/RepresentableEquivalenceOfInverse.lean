module

public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryEquivalence
public import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
# Representable equivalences from inverses in the homotopy 2-category

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Theorem 1.4.7(i) ⇔ (ii), pp. 35–36](https://math.jhu.edu/~eriehl/elements.pdf#page=49).
Currying enriched composition gives a simplicial map from `sHom A B` to the
internal hom from `sHom T A` to `sHom T B`. This sends the two invertible 2-cells
to isomorphisms between the vertices for the composite postcomposition maps
and the identities, exhibiting postcomposition by the given inverse as a
categorical inverse on each functor space.

The proof uses Mathlib's
[enriched whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L95-L98),
[enriched representable](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L212-L213)
and [simplicial composition and its vertices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialCategory/Basic.lean#L60-L66)
by Joël Riou (copyright (c) 2024 Joël Riou).
[Currying and its naturality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L145-L162)
and [currying at the tensor unit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L452-L454)
are by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou
(copyright (c) 2020 Kim Morrison).
[Vertices as maps out of the tensor unit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L79-L94)
are by Joël Riou and Jack McKoen (copyright (c) 2024 Joël Riou).
[Naturality of the simplicial Yoneda equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L307-L309)
is by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright (c) 2021 Kim Morrison).
[The induced functor on homotopy categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L536-L541)
is by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro and Emily Riehl).
[Functoriality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/Basic.lean#L46-L49)
by Tim Baumann, Stephen Morgan and Kim Morrison and
[transport of isomorphisms by functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L481-L485)
by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
are both copyright (c) 2017 Kim Morrison.
[Isomorphism classes](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/IsomorphismClasses.lean#L30-L45)
are by Yury Kudryashov (copyright (c) 2019 Yury Kudryashov).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Enriched MonoidalCategory MonoidalClosed SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {A B : C}

private theorem postcomposition_vertex (T : C) (f : A ⟶ B) :
    (curry (sHomComp T A B)).app (Opposite.op ⦋0⦌) (homEquiv' A B f) =
      functionSpaceVertexEquiv (sHom T A) (sHom T B) ((eCoyoneda SSet.{v} T).map f) := by
  have h : eHomEquiv SSet.{v} f ≫ curry (sHomComp T A B) =
      curry' (eHomWhiskerLeft SSet.{v} T f) := by
    rw [← curry_natural_left, curry', eHomWhiskerLeft, Iso.hom_inv_id_assoc]
  change _ = functionSpaceVertexEquiv (sHom T A) (sHom T B) (eHomWhiskerLeft SSet.{v} T f)
  simp only [functionSpaceVertexEquiv, homEquiv', Equiv.trans_apply,
    curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  rw [← h, yonedaEquiv_comp]
  rfl

/-- Isomorphic 1-cells induce isomorphic postcomposition vertices in each simplicial function space. -/
theorem postcomposition_isoClass_eq (T : C) {f g : A ⟶ B}
    (e : ofHom f ≅ ofHom g) :
    functionSpaceIsoClass ((eCoyoneda SSet.{v} T).map f) =
      functionSpaceIsoClass ((eCoyoneda SSet.{v} T).map g) := by
  apply Quotient.sound
  change Nonempty (HomotopyCategory.mk
    (functionSpaceVertexEquiv (sHom T A) (sHom T B) ((eCoyoneda SSet.{v} T).map f)) ≅
      HomotopyCategory.mk
        (functionSpaceVertexEquiv (sHom T A) (sHom T B) ((eCoyoneda SSet.{v} T).map g)))
  rw [← postcomposition_vertex T f, ← postcomposition_vertex T g]
  exact ⟨((homFunctor A B) ⋙ mapHomotopyCategory (curry (sHomComp T A B))).mapIso e⟩

/-- Postcomposition by the specified inverse yields the two inverse equations on
isomorphism classes of vertices of the simplicial function spaces. -/
theorem postcomposition_inverse_classes {f : A ⟶ B} {g : B ⟶ A}
    (η : 𝟙 (of A) ≅ ofHom f ≫ ofHom g) (ε : ofHom g ≫ ofHom f ≅ 𝟙 (of B)) (T : C) :
    functionSpaceIsoClass ((eCoyoneda SSet.{v} T).map f ≫ (eCoyoneda SSet.{v} T).map g) =
        functionSpaceIsoClass (𝟙 (sHom T A)) ∧
      functionSpaceIsoClass ((eCoyoneda SSet.{v} T).map g ≫ (eCoyoneda SSet.{v} T).map f) =
        functionSpaceIsoClass (𝟙 (sHom T B)) := by
  let F := eCoyoneda SSet.{v} T
  change functionSpaceIsoClass (F.map f ≫ F.map g) = functionSpaceIsoClass (𝟙 (F.obj A)) ∧
    functionSpaceIsoClass (F.map g ≫ F.map f) = functionSpaceIsoClass (𝟙 (F.obj B))
  constructor
  · rw [← F.map_comp, ← F.map_id]
    exact postcomposition_isoClass_eq T η.symm
  · rw [← F.map_comp, ← F.map_id]
    exact postcomposition_isoClass_eq T ε

/-- A 1-cell with a two-sided inverse up to invertible 2-cells is a representable
equivalence. The inverse on each functor space is postcomposition by `g`. -/
theorem isRepresentableEquivalence_of_inverse (K : InfinityCosmos C) {f : A ⟶ B} {g : B ⟶ A}
    (η : 𝟙 (of A) ≅ ofHom f ≫ ofHom g) (ε : ofHom g ≫ ofHom f ≅ 𝟙 (of B)) :
    IsRepresentableEquivalence f := by
  intro T
  let F := eCoyoneda SSet.{v} T
  let : Quasicategory (F.obj A) := K.functorSpaceQuasicategory T A
  let : Quasicategory (F.obj B) := K.functorSpaceQuasicategory T B
  exact (categoricalEquivalences_iff_exists_inverse (F.map f)).mpr
    ⟨F.map g, postcomposition_inverse_classes η ε T⟩

/-- Representable equivalences are exactly the 1-cells with two-sided inverses
up to invertible 2-cells in the homotopy 2-category. -/
theorem isRepresentableEquivalence_iff_exists_inverse (K : InfinityCosmos C) (f : A ⟶ B) :
    IsRepresentableEquivalence f ↔ ∃ g : of B ⟶ of A,
      Nonempty (𝟙 (of A) ≅ ofHom f ≫ g) ∧ Nonempty (g ≫ ofHom f ≅ 𝟙 (of B)) := by
  constructor
  · exact exists_inverse_of_representableEquivalence K
  · rintro ⟨g, ⟨η⟩, ⟨ε⟩⟩
    exact isRepresentableEquivalence_of_inverse K η ε

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory
