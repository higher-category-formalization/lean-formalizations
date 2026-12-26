module

public import LeanFormalizations.InfinityCosmos.CosmologicalFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

import RiehlVerity.InfinityCosmos.SimplicialCotensorAction

/-!
# Simplicial action of binary products

Riehl–Verity, *Elements of ∞-Category Theory*, Definition 1.2.23.
Simplicial representables preserve the ordinary binary products of an ∞-cosmos.
Their product universal property gives the joint action on the entire
simplicial hom, and insertion of the enriched identity gives the two
fixed-variable enriched functors.

The construction uses Mathlib's
[discrete equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Discrete/Basic.lean#L284-L289)
by Stephen Morgan, Kim Morrison and Floris van Doorn (copyright (c) 2017 Kim Morrison),
[transport of conical limits](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalLimits.lean#L122-L125)
by Jon Eugster, Dagur Asgeirsson and Emily Riehl (copyright (c) 2025 Jon Eugster),
[preservation of a binary fan](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Preserves/Shapes/BinaryProducts.lean#L43-L55)
by Bhavik Mehta (copyright (c) 2020 Bhavik Mehta),
[binary fan lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryFan.lean#L152-L171)
and [ordinary binary product maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L128-L163)
by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison),
[cartesian monoidal products](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L232-L265)
by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier
(copyright (c) 2019 Kim Morrison and Adam Topaz), and
[enriched whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L67-L116)
by Joël Riou (copyright (c) 2024 Joël Riou).
All rights reserved. Mathlib and adapted portions are licensed under
Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Enriched MonoidalCategory SimplicialCategory
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd toUnit)

universe v u

namespace LeanFormalizations.InfinityCosmos.SimplicialBinaryProduct

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable (K : InfinityCosmos C)

include K in
/-- Lift the two-element index into the simplicial hom universe and then
transport conical limits back along the discrete equivalence. -/
theorem hasConicalBinaryProducts : HasConicalLimitsOfShape (Discrete WalkingPair) SSet.{v} C := by
  let : HasConicalLimitsOfShape (Discrete (ULift.{v} WalkingPair)) SSet.{v} C := K.products _
  exact HasConicalLimitsOfShape.of_equiv SSet.{v} C (Discrete.equivalence Equiv.ulift.{v}).functor

include K in
/-- The ordinary binary products needed for the simplicial action come from `K`. -/
theorem hasBinaryProducts : HasBinaryProducts C := by
  let := hasConicalBinaryProducts K
  infer_instance

variable [HasBinaryProducts C]

/-- The two projections from the simplicial hom into the ordinary product
form a limiting binary fan. -/
def homIsLimit (X A B : C) :
    IsLimit (BinaryFan.mk (eHomWhiskerLeft SSet.{v} X (prod.fst : A ⨯ B ⟶ A))
      (eHomWhiskerLeft SSet.{v} X (prod.snd : A ⨯ B ⟶ B))) := by
  let := hasConicalBinaryProducts K
  exact mapIsLimitOfPreservesOfIsLimit (eCoyoneda SSet.{v} X) _ _ (prodIsProd A B)

/-- The joint action of binary products on functor spaces, specified by
precomposition with the two source projections. -/
def mapHom (A B A' B' : C) :
    sHom A A' ⊗ sHom B B' ⟶ sHom (A ⨯ B) (A' ⨯ B') :=
  BinaryFan.IsLimit.lift (homIsLimit K (A ⨯ B) A' B')
    (fst _ _ ≫ eHomWhiskerRight SSet.{v} (prod.fst : A ⨯ B ⟶ A) A')
    (snd _ _ ≫ eHomWhiskerRight SSet.{v} (prod.snd : A ⨯ B ⟶ B) B')

variable {A B A' B' A'' B'' : C}

/-- The first projection of the product of simplices is the first simplex
precomposed with the first source projection. -/
@[reassoc]
theorem mapHom_fst :
    mapHom K A B A' B' ≫ eHomWhiskerLeft SSet.{v} (A ⨯ B) (prod.fst : A' ⨯ B' ⟶ A') =
      fst _ _ ≫ eHomWhiskerRight SSet.{v} (prod.fst : A ⨯ B ⟶ A) A' :=
  BinaryFan.IsLimit.lift_fst (homIsLimit K (A ⨯ B) A' B') _ _

/-- The second projection of the product of simplices is the second simplex
precomposed with the second source projection. -/
@[reassoc]
theorem mapHom_snd :
    mapHom K A B A' B' ≫ eHomWhiskerLeft SSet.{v} (A ⨯ B) (prod.snd : A' ⨯ B' ⟶ B') =
      snd _ _ ≫ eHomWhiskerRight SSet.{v} (prod.snd : A ⨯ B ⟶ B) B' :=
  BinaryFan.IsLimit.lift_snd (homIsLimit K (A ⨯ B) A' B') _ _

omit [HasBinaryProducts C] in
private theorem comp_projection_app {X Y Z U V W : C} {n : SimplexCategoryᵒᵖ}
    (p : X ⟶ U) (q : Y ⟶ V) (r : Z ⟶ W)
    (f : (sHom U V).obj n) (g : (sHom V W).obj n)
    (x : (sHom X Y).obj n) (y : (sHom Y Z).obj n)
    (hx : (eHomWhiskerLeft SSet.{v} X q).app n x = (eHomWhiskerRight SSet.{v} p V).app n f)
    (hy : (eHomWhiskerLeft SSet.{v} Y r).app n y = (eHomWhiskerRight SSet.{v} q W).app n g) :
    (eHomWhiskerLeft SSet.{v} X r).app n ((sHomComp X Y Z).app n (x, y)) =
      (eHomWhiskerRight SSet.{v} p W).app n ((sHomComp U V W).app n (f, g)) := by
  change (sHomComp X Z W).app n ((sHomComp X Y Z).app n (x, y), _) = _
  rw [SimplicialCotensor.assoc_app]
  change (sHomComp X Y W).app n (x, (eHomWhiskerLeft SSet.{v} Y r).app n y) = _
  rw [hy]
  change (sHomComp X Y W).app n (x, (sHomComp Y V W).app n (_, g)) = _
  rw [← SimplicialCotensor.assoc_app]
  change (sHomComp X V W).app n ((eHomWhiskerLeft SSet.{v} X q).app n x, g) = _
  rw [hx]
  exact (congrArg (fun k ↦ k.app n (f, g)) (eComp_eHomWhiskerRight SSet.{v} p V W)).symm

/-- Simultaneous composition in the two variables commutes with the
simplicial product action. -/
theorem mapHom_comp :
    lift ((fst _ _ ⊗ₘ fst _ _) ≫ sHomComp A A' A'')
        ((snd _ _ ⊗ₘ snd _ _) ≫ sHomComp B B' B'') ≫ mapHom K A B A'' B'' =
      (mapHom K A B A' B' ⊗ₘ mapHom K A' B' A'' B'') ≫ sHomComp (A ⨯ B) (A' ⨯ B') (A'' ⨯ B'') := by
  apply BinaryFan.IsLimit.hom_ext (homIsLimit K (A ⨯ B) A'' B'')
  · change (_ ≫ mapHom K A B A'' B'') ≫ eHomWhiskerLeft SSet.{v} (A ⨯ B)
      (prod.fst : A'' ⨯ B'' ⟶ A'') = _
    rw [Category.assoc, mapHom_fst, ← Category.assoc, lift_fst]
    ext n w
    rcases w with ⟨⟨f, g⟩, ⟨f', g'⟩⟩
    exact (comp_projection_app prod.fst prod.fst prod.fst f f' _ _
      (congrArg (fun k ↦ k.app n (f, g)) (mapHom_fst K))
      (congrArg (fun k ↦ k.app n (f', g')) (mapHom_fst K))).symm
  · change (_ ≫ mapHom K A B A'' B'') ≫ eHomWhiskerLeft SSet.{v} (A ⨯ B)
      (prod.snd : A'' ⨯ B'' ⟶ B'') = _
    rw [Category.assoc, mapHom_snd, ← Category.assoc, lift_snd]
    ext n w
    rcases w with ⟨⟨f, g⟩, ⟨f', g'⟩⟩
    exact (comp_projection_app prod.snd prod.snd prod.snd g g' _ _
      (congrArg (fun k ↦ k.app n (f, g)) (mapHom_snd K))
      (congrArg (fun k ↦ k.app n (f', g')) (mapHom_snd K))).symm

/-- Componentwise simplex composition agrees with composition of the two
product simplices in every degree. -/
theorem mapHom_comp_app (n : SimplexCategoryᵒᵖ)
    (f : (sHom A A').obj n) (g : (sHom B B').obj n)
    (f' : (sHom A' A'').obj n) (g' : (sHom B' B'').obj n) :
    (mapHom K A B A'' B'').app n ((sHomComp A A' A'').app n (f, f'),
        (sHomComp B B' B'').app n (g, g')) =
      (sHomComp (A ⨯ B) (A' ⨯ B') (A'' ⨯ B'')).app n
        ((mapHom K A B A' B').app n (f, g), (mapHom K A' B' A'' B'').app n (f', g')) :=
  congrArg (fun k ↦ k.app n ((f, g), (f', g'))) (mapHom_comp K)

omit [HasBinaryProducts C] in
private theorem whiskerRight_vertex {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet.{v} g ≫ eHomWhiskerRight SSet.{v} f Z = eHomEquiv SSet.{v} (f ≫ g) := by
  rw [eHomWhiskerRight, eHomEquiv_comp]
  rfl

omit [HasBinaryProducts C] in
private theorem whiskerLeft_vertex {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet.{v} f ≫ eHomWhiskerLeft SSet.{v} X g = eHomEquiv SSet.{v} (f ≫ g) := by
  rw [eHomWhiskerLeft, eHomEquiv_comp, unitors_inv_equal, rightUnitor_inv_comp_tensorHom_assoc]

/-- At vertices the simplicial action is the ordinary product of morphisms. -/
theorem vertex_mapHom (f : A ⟶ A') (g : B ⟶ B') :
    lift (eHomEquiv SSet.{v} f) (eHomEquiv SSet.{v} g) ≫ mapHom K A B A' B' =
      eHomEquiv SSet.{v} (prod.map f g) := by
  apply BinaryFan.IsLimit.hom_ext (homIsLimit K (A ⨯ B) A' B')
  · change (_ ≫ mapHom K A B A' B') ≫ eHomWhiskerLeft SSet.{v} (A ⨯ B)
      (prod.fst : A' ⨯ B' ⟶ A') =
        eHomEquiv SSet.{v} (prod.map f g) ≫ eHomWhiskerLeft SSet.{v} (A ⨯ B) prod.fst
    rw [Category.assoc, mapHom_fst, ← Category.assoc, lift_fst,
      whiskerRight_vertex, whiskerLeft_vertex, prod.map_fst]
  · change (_ ≫ mapHom K A B A' B') ≫ eHomWhiskerLeft SSet.{v} (A ⨯ B)
      (prod.snd : A' ⨯ B' ⟶ B') =
        eHomEquiv SSet.{v} (prod.map f g) ≫ eHomWhiskerLeft SSet.{v} (A ⨯ B) prod.snd
    rw [Category.assoc, mapHom_snd, ← Category.assoc, lift_snd,
      whiskerRight_vertex, whiskerLeft_vertex, prod.map_snd]

/-- A pair of enriched identities is sent to the enriched identity of the product. -/
theorem mapHom_id (A B : C) :
    lift (eId SSet.{v} A) (eId SSet.{v} B) ≫ mapHom K A B A B = eId SSet.{v} (A ⨯ B) := by
  simpa only [eHomEquiv_id, prod.map_id_id] using vertex_mapHom K (𝟙 A) (𝟙 B)

/-- The enriched endofunctor multiplying on the right by a fixed object. -/
def fixedRight (B : C) : EnrichedFunctor SSet.{v} C C where
  obj A := A ⨯ B
  map A A' := lift (𝟙 _) (toUnit _ ≫ eId SSet.{v} B) ≫ mapHom K A B A' B
  map_id A := mapHom_id K A B
  map_comp A A' A'' := by
    ext n w
    rcases w with ⟨f, g⟩
    let i := (eId SSet.{v} B).app n PUnit.unit
    change (mapHom K A B A'' B).app n ((sHomComp A A' A'').app n (f, g), i) =
      (sHomComp (A ⨯ B) (A' ⨯ B) (A'' ⨯ B)).app n
        ((mapHom K A B A' B).app n (f, i), (mapHom K A' B A'' B).app n (g, i))
    rw [← mapHom_comp_app]
    exact congrArg (fun j ↦ (mapHom K A B A'' B).app n (_, j))
      (congrArg (fun k ↦ k.app n i) (e_comp_id SSet.{v} B B)).symm

/-- The enriched endofunctor multiplying on the left by a fixed object. -/
def fixedLeft (A : C) : EnrichedFunctor SSet.{v} C C where
  obj B := A ⨯ B
  map B B' := lift (toUnit _ ≫ eId SSet.{v} A) (𝟙 _) ≫ mapHom K A B A B'
  map_id B := mapHom_id K A B
  map_comp B B' B'' := by
    ext n w
    rcases w with ⟨f, g⟩
    let i := (eId SSet.{v} A).app n PUnit.unit
    change (mapHom K A B A B'').app n (i, (sHomComp B B' B'').app n (f, g)) =
      (sHomComp (A ⨯ B) (A ⨯ B') (A ⨯ B'')).app n
        ((mapHom K A B A B').app n (i, f), (mapHom K A B' A B'').app n (i, g))
    rw [← mapHom_comp_app]
    exact congrArg (fun j ↦ (mapHom K A B A B'').app n (j, _))
      (congrArg (fun k ↦ k.app n i) (e_comp_id SSet.{v} A A)).symm

/-- On ordinary maps the enriched right factor acts by the product with its identity. -/
theorem fixedRight_map (B : C) (f : A ⟶ A') :
    (underlyingFunctor (fixedRight K B)).map f = prod.map f (𝟙 B) := by
  apply (eHomEquiv SSet.{v}).symm_apply_eq.mpr
  change eHomEquiv SSet.{v} f ≫
    (lift (𝟙 _) (toUnit _ ≫ eId SSet.{v} B) ≫ mapHom K A B A' B) = _
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id,
    ← Category.assoc, CartesianMonoidalCategory.comp_toUnit, CartesianMonoidalCategory.toUnit_unit,
    Category.id_comp]
  have h := vertex_mapHom K f (𝟙 B)
  rw [eHomEquiv_id] at h
  exact h

/-- On ordinary maps the enriched left factor acts by the product with its identity. -/
theorem fixedLeft_map (A : C) (g : B ⟶ B') :
    (underlyingFunctor (fixedLeft K A)).map g = prod.map (𝟙 A) g := by
  apply (eHomEquiv SSet.{v}).symm_apply_eq.mpr
  change eHomEquiv SSet.{v} g ≫
    (lift (toUnit _ ≫ eId SSet.{v} A) (𝟙 _) ≫ mapHom K A B A B') = _
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id,
    ← Category.assoc, CartesianMonoidalCategory.comp_toUnit, CartesianMonoidalCategory.toUnit_unit,
    Category.id_comp]
  have h := vertex_mapHom K (𝟙 A) g
  rw [eHomEquiv_id] at h
  exact h

end

end LeanFormalizations.InfinityCosmos.SimplicialBinaryProduct
