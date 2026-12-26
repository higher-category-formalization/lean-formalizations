module

public import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryExponentials
public import RiehlVerity.InfinityCosmos.SimplicialBinaryProduct

/-!
# Joint binary product action in the homotopy 2-category

Riehl–Verity, *Elements of ∞-Category Theory*, Proposition 1.4.5(i)–(ii)
([author PDF](https://math.jhu.edu/~eriehl/elements.pdf#page=49)).
The joint action on two native hom-categories is obtained by applying the
homotopy category functor to the simplicial product action. The two
projection equations identify it by actual whiskering in the homotopy 2-category.

We use these Mathlib APIs.

* Joël Riou (copyright (c) 2025) gives the [product comparison on objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HoFunctorMonoidal.lean#L155-L163)
  and the [monoidal structure of the homotopy category functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HoFunctorMonoidal.lean#L395-L408).
* Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro and
  Emily Riehl) give the [homotopy category functor and its action on vertices and edges](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L597-L613).
* Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier (copyright (c) 2019
  Kim Morrison and Adam Topaz) prove [compatibility of the monoidal comparison with projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L918-L924).
  The [chosen products in `Cat`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Cat.lean#L48-L61)
  are due to Nicolas Rolland (copyright (c) 2024).
* Stephen Morgan and Kim Morrison (copyright (c) 2017 Kim Morrison) give
  [projection functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Products/Basic.lean#L170-L182)
  and the [product of functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Products/Basic.lean#L260-L266).
* Joël Riou (copyright (c) 2024) gives [composition of enriched vertices and simplicial precomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L61-L69)
  and the [identification of ordinary morphisms with vertices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialCategory/Basic.lean#L63-L66)
  using the [unit-hom equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L79-L94)
  of Joël Riou and Jack McKoen (copyright (c) 2024 Joël Riou).
* Mario Carneiro and Emily Riehl (copyright (c) 2025 Mario Carneiro) define
  [horizontal composition with endpoint transports](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/CatEnriched.lean#L255-L261)
  and the [whiskering it induces](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/CatEnriched.lean#L318-L321).
  Yuma Mizuno (copyright (c) 2021) defines the [precomposition functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L462-L466).
* Yury Kudryashov (copyright (c) 2019) [bundles functors as morphisms in `Cat`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Cat.lean#L68-L89).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed
under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Enriched MonoidalCategory SimplicialCategory
open scoped Bicategory Simplicial

universe u v w w'

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The native functor induced by a map out of the tensor of two simplicial homs. -/
def binarySimplicialHomFunctor {A B A' B' X Y : C}
    (m : sHom A A' ⊗ sHom B B' ⟶ sHom X Y) :
    (of A ⟶ of A') × (of B ⟶ of B') ⥤ (of X ⟶ of Y) :=
  (((homFunctor A A').prod (homFunctor B B')).toCatHom ≫
    Functor.LaxMonoidal.μ SSet.hoFunctor (sHom A A') (sHom B B') ≫
    SSet.hoFunctor.map m ≫ (homFunctorIso X Y).inv).toFunctor

/-- The induced native functor agrees with the homotopy category of the simplicial map
after the binary comparison for the homotopy category functor. -/
theorem binarySimplicialHomFunctor_comp_homFunctor {A B A' B' X Y : C}
    (m : sHom A A' ⊗ sHom B B' ⟶ sHom X Y) :
    binarySimplicialHomFunctor m ⋙ homFunctor X Y =
      (homFunctor A A').prod (homFunctor B B') ⋙
        (Functor.LaxMonoidal.μ SSet.hoFunctor (sHom A A') (sHom B B')).toFunctor ⋙
        SSet.mapHomotopyCategory m := by
  let homComparisons : Cat.of ((of A ⟶ of A') × (of B ⟶ of B')) ⟶
      SSet.hoFunctor.obj (sHom A A') ⊗ SSet.hoFunctor.obj (sHom B B') :=
    ((homFunctor A A').prod (homFunctor B B')).toCatHom
  let μ := Functor.LaxMonoidal.μ SSet.hoFunctor (sHom A A') (sHom B B')
  have h : (homComparisons ≫ μ ≫ SSet.hoFunctor.map m ≫ (homFunctorIso X Y).inv) ≫
      (homFunctorIso X Y).hom = homComparisons ≫ μ ≫ SSet.hoFunctor.map m := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg Cat.Hom.toFunctor h

/-- Precomposition in a native hom-category agrees with applying the homotopy
category functor to simplicial precomposition. -/
theorem precomp_comp_homFunctor {X X' : C} (Y : C) [SSet.Quasicategory (sHom X' Y)]
    (f : X ⟶ X') :
    Bicategory.precomp (of Y) (ofHom f) ⋙ homFunctor X Y =
      homFunctor X' Y ⋙ SSet.mapHomotopyCategory (eHomWhiskerRight SSet.{v} f Y) := by
  have hobj (g : of X' ⟶ of Y) :
      (homFunctor X Y).obj (ofHom f ≫ g) =
        (SSet.mapHomotopyCategory (eHomWhiskerRight SSet.{v} f Y)).obj
          ((homFunctor X' Y).obj g) := by
    have h : eHomEquiv SSet.{v} (f ≫ (show X' ⟶ Y from g)) =
        eHomEquiv SSet.{v} (show X' ⟶ Y from g) ≫ eHomWhiskerRight SSet.{v} f Y := by
      rw [eHomEquiv_comp, eHomWhiskerRight]
      rfl
    exact congrArg (fun a ↦ SSet.HomotopyCategory.mk ((sHom X Y).unitHomEquiv a)) h
  refine CategoryTheory.Functor.ext hobj ?_
  intro g g' α
  have h : CatEnriched.hComp (𝟙 (CatEnrichedOrdinary.homEquiv (ofHom f)))
      (CatEnrichedOrdinary.Hom.base α) =
        (SSet.mapHomotopyCategory (eHomWhiskerRight SSet.{v} f Y)).map (twoCellEquiv α) := by
    obtain ⟨e, he⟩ := exists_edge α
    let composeWithId (a : (homFunctor X' Y).obj g ⟶ (homFunctor X' Y).obj g') :=
      CatEnriched.hComp (𝟙 (CatEnrichedOrdinary.homEquiv (ofHom f))) a
    change composeWithId (twoCellEquiv α) = _
    rw [← he]
    -- The degenerate edge at f represents the constant family in simplicial precomposition.
    let d := (SSet.Edge.id (homEquiv' X X' f)).toTruncated
    let k := (d.tensor e.toTruncated).map ((SSet.truncation 2).map (sHomComp X X' Y))
    change SSet.HomotopyCategory.homMk (SSet.Edge.ofTruncated (X := sHom X Y) k) =
      SSet.HomotopyCategory.homMk (e.map (eHomWhiskerRight SSet.{v} f Y))
    apply congrArg SSet.HomotopyCategory.homMk
    apply SSet.Edge.ext
    have hσ := NatTrans.naturality_apply (eHomEquiv SSet.{v} f)
      (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit
    exact congrArg (fun x ↦ (sHomComp X X' Y).app (Opposite.op ⦋1⦌) (x, e.edge)) hσ.symm
  exact congrArg (fun a ↦ eqToHom (hobj g) ≫ a ≫ eqToHom (hobj g').symm) h

/-- The strict native hom comparison can be canceled from a functor equality. -/
theorem homFunctor_comp_injective {D : Type w} [Category.{w'} D] (X Y : C) :
    Function.Injective (fun F : D ⥤ (of X ⟶ of Y) ↦ F ⋙ homFunctor X Y) := by
  intro F G h
  let inverse := (homFunctorIso X Y).inv.toFunctor
  have h' : homFunctor X Y ⋙ inverse = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (homFunctorIso X Y).hom_inv_id
  have he : F ⋙ (homFunctor X Y ⋙ inverse) = G ⋙ (homFunctor X Y ⋙ inverse) :=
    congrArg (fun H ↦ H ⋙ inverse) h
  simpa only [h', Functor.comp_id] using he

variable [HasBinaryProducts C] (K : InfinityCosmos C)

/-- The joint binary product functor on native hom-categories. -/
def binaryProductFunctor (A B A' B' : C) :
    (of A ⟶ of A') × (of B ⟶ of B') ⥤ (of (A ⨯ B) ⟶ of (A' ⨯ B')) :=
  binarySimplicialHomFunctor (SimplicialBinaryProduct.mapHom K A B A' B')

/-- The native product agrees with the actual simplicial binary product map under the
hom comparisons. -/
theorem binaryProductFunctor_comp_homFunctor (A B A' B' : C) :
    binaryProductFunctor K A B A' B' ⋙ homFunctor (A ⨯ B) (A' ⨯ B') =
      (homFunctor A A').prod (homFunctor B B') ⋙
        (Functor.LaxMonoidal.μ SSet.hoFunctor (sHom A A') (sHom B B')).toFunctor ⋙
        SSet.mapHomotopyCategory (SimplicialBinaryProduct.mapHom K A B A' B') :=
  binarySimplicialHomFunctor_comp_homFunctor _

/-- On 1-cells, the native product functor is the chosen product of morphisms. -/
@[simp]
theorem binaryProductFunctor_obj {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    (binaryProductFunctor K A B A' B').obj (ofHom f, ofHom g) = ofHom (prod.map f g) := by
  apply (homFunctor_obj_bijective (A ⨯ B) (A' ⨯ B')).injective
  rw [← Functor.comp_obj, binaryProductFunctor_comp_homFunctor]
  exact congrArg (fun a ↦ SSet.HomotopyCategory.mk ((sHom (A ⨯ B) (A' ⨯ B')).unitHomEquiv a))
    (SimplicialBinaryProduct.vertex_mapHom K f g)

/-- The first projection of a product 2-cell is its first component precomposed
with the first source projection, as an equality of native whiskering functors. -/
theorem binaryProductFunctor_fst (A B A' B' : C) :
    binaryProductFunctor K A B A' B' ⋙
        Bicategory.postcomp (of (A ⨯ B)) (ofHom (prod.fst : A' ⨯ B' ⟶ A')) =
      CategoryTheory.Prod.fst (of A ⟶ of A') (of B ⟶ of B') ⋙
        Bicategory.precomp (of A') (ofHom (prod.fst : A ⨯ B ⟶ A)) := by
  let := K.functorSpaceQuasicategory (A ⨯ B) (A' ⨯ B')
  let := K.functorSpaceQuasicategory A A'
  apply homFunctor_comp_injective (A ⨯ B) A'
  dsimp only
  rw [Functor.assoc (CategoryTheory.Prod.fst _ _), precomp_comp_homFunctor,
    Functor.assoc, postcomp_comp_homFunctor, postcomposition, ← Functor.assoc,
    binaryProductFunctor_comp_homFunctor]
  let m := SimplicialBinaryProduct.mapHom K A B A' B'
  let q := eHomWhiskerLeft SSet.{v} (A ⨯ B) (prod.fst : A' ⨯ B' ⟶ A')
  let p := eHomWhiskerRight SSet.{v} (prod.fst : A ⨯ B ⟶ A) A'
  let π := CartesianMonoidalCategory.fst (sHom A A') (sHom B B')
  let homComparisons : Cat.of ((of A ⟶ of A') × (of B ⟶ of B')) ⟶
      SSet.hoFunctor.obj (sHom A A') ⊗ SSet.hoFunctor.obj (sHom B B') :=
    ((homFunctor A A').prod (homFunctor B B')).toCatHom
  have hm : m ≫ q = π ≫ p := SimplicialBinaryProduct.mapHom_fst K
  have h : homComparisons ≫ Functor.LaxMonoidal.μ SSet.hoFunctor (sHom A A') (sHom B B') ≫
      SSet.hoFunctor.map m ≫ SSet.hoFunctor.map q =
      homComparisons ≫ CartesianMonoidalCategory.fst _ _ ≫ SSet.hoFunctor.map p := by
    rw [← SSet.hoFunctor.map_comp, hm, SSet.hoFunctor.map_comp, Functor.Monoidal.μ_fst_assoc]
  exact congrArg Cat.Hom.toFunctor h

/-- The second projection of a product 2-cell is its second component precomposed
with the second source projection, as an equality of native whiskering functors. -/
theorem binaryProductFunctor_snd (A B A' B' : C) :
    binaryProductFunctor K A B A' B' ⋙
        Bicategory.postcomp (of (A ⨯ B)) (ofHom (prod.snd : A' ⨯ B' ⟶ B')) =
      CategoryTheory.Prod.snd (of A ⟶ of A') (of B ⟶ of B') ⋙
        Bicategory.precomp (of B') (ofHom (prod.snd : A ⨯ B ⟶ B)) := by
  let := K.functorSpaceQuasicategory (A ⨯ B) (A' ⨯ B')
  let := K.functorSpaceQuasicategory B B'
  apply homFunctor_comp_injective (A ⨯ B) B'
  dsimp only
  rw [Functor.assoc (CategoryTheory.Prod.snd _ _), precomp_comp_homFunctor,
    Functor.assoc, postcomp_comp_homFunctor, postcomposition, ← Functor.assoc,
    binaryProductFunctor_comp_homFunctor]
  let m := SimplicialBinaryProduct.mapHom K A B A' B'
  let q := eHomWhiskerLeft SSet.{v} (A ⨯ B) (prod.snd : A' ⨯ B' ⟶ B')
  let p := eHomWhiskerRight SSet.{v} (prod.snd : A ⨯ B ⟶ B) B'
  let π := CartesianMonoidalCategory.snd (sHom A A') (sHom B B')
  let homComparisons : Cat.of ((of A ⟶ of A') × (of B ⟶ of B')) ⟶
      SSet.hoFunctor.obj (sHom A A') ⊗ SSet.hoFunctor.obj (sHom B B') :=
    ((homFunctor A A').prod (homFunctor B B')).toCatHom
  have hm : m ≫ q = π ≫ p := SimplicialBinaryProduct.mapHom_snd K
  have h : homComparisons ≫ Functor.LaxMonoidal.μ SSet.hoFunctor (sHom A A') (sHom B B') ≫
      SSet.hoFunctor.map m ≫ SSet.hoFunctor.map q =
      homComparisons ≫ CartesianMonoidalCategory.snd _ _ ≫ SSet.hoFunctor.map p := by
    rw [← SSet.hoFunctor.map_comp, hm, SSet.hoFunctor.map_comp, Functor.Monoidal.μ_snd_assoc]
  exact congrArg Cat.Hom.toFunctor h

end

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory
