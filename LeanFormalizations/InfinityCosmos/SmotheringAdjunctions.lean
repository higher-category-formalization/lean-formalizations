module

public import LeanFormalizations.InfinityCosmos.MinimalAdjunction
public import LeanFormalizations.InfinityCosmos.SmotheringEquivalences

import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Lifting adjunctions through smothering 2-functors

Riehl–Verity, *Elements of ∞-Category Theory*, Lemma 3.6.7 and
Exercise 3.6.iii. Local fullness lifts a missing unit or counit.
The two zigzags have invertible images, hence are invertible by local
conservativity. Lemma 2.1.11 then gives an adjunction preserving the
prescribed cell. Uniqueness of the other cell in the target recovers
the whole given adjunction. We apply this to the comparison from the
homotopy 2-category of the enriched slice to the strict slice.

The image calculation follows the local proof in
`CosmologicalAdjunctionTransport.lean`. It uses Mathlib's
[triangle composites and adjunction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L49-L97)
and [mapping of adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L374-L401)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno), the
[mate bijection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L61-L86)
by Yuma Mizuno and Joël Riou (copyright (c) 2025 Yuma Mizuno), and
[surjectivity for full functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L70-L80)
by Kim Morrison (copyright (c) 2018 Kim Morrison). All rights reserved.
Mathlib is licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w u' v' w'

namespace LeanFormalizations.InfinityCosmos

noncomputable section

section

variable {D : Type u} {E : Type u'} [Bicategory.{w, v} D] [Bicategory.{w', v'} E]
    {X Y : D} {f : X ⟶ Y} {g : Y ⟶ X}

/-- Two adjunctions on the same arrows with the same counit have the
same unit, by injectivity of mates and the right triangles. -/
theorem unit_eq_of_counit_eq (a b : Bicategory.Adjunction f g)
    (h : a.counit = b.counit) : a.unit = b.unit := by
  apply (a.homEquiv₁ (g := 𝟙 X) (h := g)).injective
  rw [Bicategory.Adjunction.homEquiv₁_apply, Bicategory.Adjunction.homEquiv₁_apply]
  have t := a.right_triangle.trans b.right_triangle.symm
  simp [rightZigzag, bicategoricalComp, ← h] at t
  simpa only [Category.assoc] using congrArg (· ≫ (λ_ g).hom) t

namespace MinimalAdjunction

variable (η : 𝟙 X ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 Y)
    [IsIso (leftZigzag η ε)] [IsIso (rightZigzag η ε)]

/-- Transport the corrected adjunction along the first triangle
automorphism, so that the original counit is retained. -/
def adjunctionWithCounit : Bicategory.Adjunction f g :=
  HomotopyTwoCategory.transportLeftAdjoint (adjunction η ε) (leftIso η ε)

theorem adjunctionWithCounit_unit :
    (adjunctionWithCounit η ε).unit = η ≫ (leftIso η ε).inv ▷ g := rfl

theorem adjunctionWithCounit_counit :
    (adjunctionWithCounit η ε).counit = ε := by
  change g ◁ (leftIso η ε).hom ≫ g ◁ (leftIso η ε).inv ≫ ε = _
  simp

end MinimalAdjunction

private theorem map_zigzags (F : Pseudofunctor D E)
    (a : Bicategory.Adjunction (F.map f) (F.map g))
    {η : 𝟙 X ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 Y}
    (hη : F.map₂ η = (F.mapId X).hom ≫ a.unit ≫ (F.mapComp f g).inv)
    (hε : F.map₂ ε = (F.mapComp g f).hom ≫ a.counit ≫ (F.mapId Y).inv) :
    F.map₂ (leftZigzag η ε) = F.map₂ ((λ_ f).hom ≫ (ρ_ f).inv) ∧
    F.map₂ (rightZigzag η ε) = F.map₂ ((ρ_ g).hom ≫ (λ_ g).inv) := by
  constructor
  · simp [leftZigzag, bicategoricalComp, F.map₂_iso_inv, hη, hε]
    have t := a.left_triangle
    simp [leftZigzag, bicategoricalComp, -Bicategory.Adjunction.left_triangle] at t
    rw [reassoc_of% t]
  · simp [rightZigzag, bicategoricalComp, F.map₂_iso_inv, hη, hε]
    have t := a.right_triangle
    simp [rightZigzag, bicategoricalComp, -Bicategory.Adjunction.right_triangle] at t
    rw [reassoc_of% t]

namespace IsSmotheringTwoFunctor

variable [Bicategory.Strict D] [Bicategory.Strict E] {F : StrictPseudofunctor D E}
    (hF : IsSmotheringTwoFunctor F)

include hF

/-- The tentative lifts need only have the right images. The triangle
identities in the target give invertible zigzags in the source. -/
theorem isIso_zigzags (a : Bicategory.Adjunction (F.map f) (F.map g))
    {η : 𝟙 X ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 Y}
    (hη : F.map₂ η = (F.mapId X).hom ≫ a.unit ≫ (F.mapComp f g).inv)
    (hε : F.map₂ ε = (F.mapComp g f).hom ≫ a.counit ≫ (F.mapId Y).inv) :
    IsIso (leftZigzag η ε) ∧ IsIso (rightZigzag η ε) := by
  obtain ⟨hl, hr⟩ := map_zigzags F.toPseudofunctor a hη hε
  constructor
  · let : (F.mapFunctor X Y).ReflectsIsomorphisms := (hF.locally X Y).reflectsIsomorphisms
    have : IsIso ((F.mapFunctor X Y).map (leftZigzag η ε)) := by
      change IsIso (F.toPseudofunctor.map₂ (leftZigzag η ε))
      rw [hl]
      exact (F.mapFunctor X Y).map_isIso _
    exact isIso_of_reflects_iso _ (F.mapFunctor X Y)
  · let : (F.mapFunctor Y X).ReflectsIsomorphisms := (hF.locally Y X).reflectsIsomorphisms
    have : IsIso ((F.mapFunctor Y X).map (rightZigzag η ε)) := by
      change IsIso (F.toPseudofunctor.map₂ (rightZigzag η ε))
      rw [hr]
      exact (F.mapFunctor Y X).map_isIso _
    exact isIso_of_reflects_iso _ (F.mapFunctor Y X)

private theorem exists_map₂ {s t : X ⟶ Y} (α : F.map s ⟶ F.map t) :
    ∃ β : s ⟶ t, F.map₂ β = α := by
  let : (F.mapFunctor X Y).Full := (hF.locally X Y).full
  exact (F.mapFunctor X Y).map_surjective α

/-- Lift an adjunction on the given 1-cells, preserving a specified lift of its unit. -/
theorem liftAdjunctionWithUnit (a : Bicategory.Adjunction (F.map f) (F.map g))
    (η : 𝟙 X ⟶ f ≫ g)
    (hη : F.map₂ η = (F.mapId X).hom ≫ a.unit ≫ (F.mapComp f g).inv) :
    ∃ b : Bicategory.Adjunction f g, b.unit = η ∧ F.mapAdjunction b = a := by
  obtain ⟨ε, hε⟩ := hF.exists_map₂ (s := g ≫ f) (t := 𝟙 Y)
    ((F.mapComp g f).hom ≫ a.counit ≫ (F.mapId Y).inv)
  obtain ⟨hl, hr⟩ := hF.isIso_zigzags a hη hε
  let b := MinimalAdjunction.adjunction η ε
  have hu : (F.mapAdjunction b).unit = a.unit := by
    change (F.mapId X).inv ≫ F.map₂ η ≫ (F.mapComp f g).hom = _
    rw [hη]
    simp
  exact ⟨b, rfl, Bicategory.Adjunction.ext hu (counit_eq_of_unit_eq _ _ hu)⟩

/-- Lift an adjunction on the given 1-cells, preserving a specified lift of its counit. -/
theorem liftAdjunctionWithCounit (a : Bicategory.Adjunction (F.map f) (F.map g))
    (ε : g ≫ f ⟶ 𝟙 Y)
    (hε : F.map₂ ε = (F.mapComp g f).hom ≫ a.counit ≫ (F.mapId Y).inv) :
    ∃ b : Bicategory.Adjunction f g, b.counit = ε ∧ F.mapAdjunction b = a := by
  obtain ⟨η, hη⟩ := hF.exists_map₂ (s := 𝟙 X) (t := f ≫ g)
    ((F.mapId X).hom ≫ a.unit ≫ (F.mapComp f g).inv)
  obtain ⟨hl, hr⟩ := hF.isIso_zigzags a hη hε
  let b := MinimalAdjunction.adjunctionWithCounit η ε
  have hb : b.counit = ε := MinimalAdjunction.adjunctionWithCounit_counit η ε
  have hc : (F.mapAdjunction b).counit = a.counit := by
    change (F.mapComp g f).inv ≫ F.map₂ b.counit ≫ (F.mapId Y).hom = _
    rw [hb, hε]
    simp
  exact ⟨b, hb, Bicategory.Adjunction.ext (unit_eq_of_counit_eq _ _ hc) hc⟩

/-- On specified lifts of the 1-cells, the image of the lifted adjunction
is the original adjunction. -/
theorem liftAdjunction (a : Bicategory.Adjunction (F.map f) (F.map g)) :
    ∃ b : Bicategory.Adjunction f g, F.mapAdjunction b = a := by
  obtain ⟨η, hη⟩ := hF.exists_map₂ (s := 𝟙 X) (t := f ≫ g)
    ((F.mapId X).hom ≫ a.unit ≫ (F.mapComp f g).inv)
  obtain ⟨b, _, hb⟩ := hF.liftAdjunctionWithUnit a η hη
  exact ⟨b, hb⟩

/-- Lemma 3.6.7. Lift an arbitrary adjunction, including its endpoints
and both arrows. The heterogeneous equalities identify the data after
transport along the endpoint and arrow equalities. -/
theorem createsAdjunction {U V : E} {l : U ⟶ V} {r : V ⟶ U}
    (a : Bicategory.Adjunction l r) :
    ∃ (X Y : D) (f : X ⟶ Y) (g : Y ⟶ X) (b : Bicategory.Adjunction f g),
      F.obj X = U ∧ F.obj Y = V ∧ HEq (F.map f) l ∧ HEq (F.map g) r ∧
      HEq (F.mapAdjunction b) a := by
  obtain ⟨X, rfl⟩ := hF.surjective U
  obtain ⟨Y, rfl⟩ := hF.surjective V
  obtain ⟨f, rfl⟩ := (hF.locally X Y).surjective l
  obtain ⟨g, rfl⟩ := (hF.locally Y X).surjective r
  obtain ⟨b, hb⟩ := hF.liftAdjunction (f := f) (g := g) a
  exact ⟨X, Y, f, g, b, rfl, rfl, HEq.rfl, HEq.rfl, heq_of_eq hb⟩

end IsSmotheringTwoFunctor

end

namespace Slice

open HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K : InfinityCosmos C}
    {B : C} {p q : K.Slice B} {f : p ⟶ q} {g : q ⟶ p}
    (a : Bicategory.Adjunction (asMap (ofHom f)) (asMap (ofHom g)))

/-- Lift a strict-slice adjunction with a specified fibered unit. -/
theorem exists_fiberedAdjunctionWithUnit (η : 𝟙 (of p) ⟶ ofHom f ≫ ofHom g)
    (hη : (comparisonTwoFunctor K B).map₂ η = a.unit) :
    ∃ b : Bicategory.Adjunction (ofHom f) (ofHom g),
      b.unit = η ∧ (comparisonTwoFunctor K B).mapAdjunction b = a := by
  apply (comparisonTwoFunctor_isSmothering K B).2.2.liftAdjunctionWithUnit a η
  change (comparisonTwoFunctor K B).map₂ η = 𝟙 _ ≫ a.unit ≫ 𝟙 _
  exact hη.trans ((Category.id_comp _).trans (Category.comp_id a.unit)).symm

/-- Lift a strict-slice adjunction with a specified fibered counit. -/
theorem exists_fiberedAdjunctionWithCounit (ε : ofHom g ≫ ofHom f ⟶ 𝟙 (of q))
    (hε : (comparisonTwoFunctor K B).map₂ ε = a.counit) :
    ∃ b : Bicategory.Adjunction (ofHom f) (ofHom g),
      b.counit = ε ∧ (comparisonTwoFunctor K B).mapAdjunction b = a := by
  apply (comparisonTwoFunctor_isSmothering K B).2.2.liftAdjunctionWithCounit a ε
  change (comparisonTwoFunctor K B).map₂ ε = 𝟙 _ ≫ a.counit ≫ 𝟙 _
  exact hε.trans ((Category.id_comp _).trans (Category.comp_id a.counit)).symm

/-- Every adjunction between strict triangles lifts to a fibered
adjunction on those triangles with exactly that image. -/
theorem exists_fiberedAdjunction :
    ∃ b : Bicategory.Adjunction (ofHom f) (ofHom g),
      (comparisonTwoFunctor K B).mapAdjunction b = a :=
  (comparisonTwoFunctor_isSmothering K B).2.2.liftAdjunction a

end Slice

end

end LeanFormalizations.InfinityCosmos
