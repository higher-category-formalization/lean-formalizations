module

public import LeanFormalizations.InfinityCosmos.SliceComparison

import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Smothering 2-functors reflect and create equivalences

Riehl–Verity, *Elements of ∞-Category Theory*, Lemma 3.6.3 and
Proposition 3.6.4(i). Lift the given pair of invertible 2-cells
without triangle identities. Adjointification preserves the lifted
unit and may change the lifted counit. When the target data are already
an adjoint equivalence, uniqueness of the counit shows that the resulting
adjoint equivalence maps to the original one.

We use Mathlib's
[adjointification of a pair of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L241-L289)
and [transport of adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L374-L401)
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
    [Bicategory.Strict D] [Bicategory.Strict E]
    {F : StrictPseudofunctor D E} {X Y : D}

/-- The image of an adjoint equivalence under a strict 2-functor. -/
def mapEquivalence (F : StrictPseudofunctor D E) (e : Bicategory.Equivalence X Y) :
    Bicategory.Equivalence (F.obj X) (F.obj Y) where
  hom := F.map e.hom
  inv := F.map e.inv
  unit := (F.mapId X).symm ≪≫ (F.mapFunctor X X).mapIso e.unit ≪≫ F.mapComp e.hom e.inv
  counit := (F.mapComp e.inv e.hom).symm ≪≫ (F.mapFunctor Y Y).mapIso e.counit ≪≫ F.mapId Y
  left_triangle := Iso.ext (F.mapAdjunction e.adj).left_triangle

/-- A lift of the specified equivalence data, before adjointification.
The two image equations include the comparisons for identities and
composition and the identifications of the chosen arrows. -/
structure EquivalenceLift (F : StrictPseudofunctor D E)
    {f' : F.obj X ⟶ F.obj Y} {g' : F.obj Y ⟶ F.obj X}
    (η : 𝟙 (F.obj X) ≅ f' ≫ g') (ε : g' ≫ f' ≅ 𝟙 (F.obj Y))
    (f : X ⟶ Y) (g : Y ⟶ X) where
  map_hom : F.map f = f'
  map_inv : F.map g = g'
  unit : 𝟙 X ≅ f ≫ g
  counit : g ≫ f ≅ 𝟙 Y
  map_unit : (F.mapFunctor X X).mapIso unit = F.mapId X ≪≫ η ≪≫
    (eqToIso (congrArg₂ (· ≫ ·) map_hom map_inv)).symm ≪≫ (F.mapComp f g).symm
  map_counit : (F.mapFunctor Y Y).mapIso counit = F.mapComp g f ≪≫
    eqToIso (congrArg₂ (· ≫ ·) map_inv map_hom) ≪≫ ε ≪≫ (F.mapId Y).symm

namespace EquivalenceLift

variable {f' : F.obj X ⟶ F.obj Y} {g' : F.obj Y ⟶ F.obj X}
    {η : 𝟙 (F.obj X) ≅ f' ≫ g'} {ε : g' ≫ f' ≅ 𝟙 (F.obj Y)}
    {f : X ⟶ Y} {g : Y ⟶ X} (s : EquivalenceLift F η ε f g)

/-- Adjointify the lifted pair by changing the counit, retaining both
lifted arrows and the lifted unit. -/
def equivalence : Bicategory.Equivalence X Y :=
  Bicategory.Equivalence.mkOfAdjointifyCounit s.unit s.counit

theorem equivalence_hom : s.equivalence.hom = f := rfl
theorem equivalence_inv : s.equivalence.inv = g := rfl
theorem equivalence_unit : s.equivalence.unit = s.unit := rfl

end EquivalenceLift

namespace IsSmotheringTwoFunctor

variable (hF : IsSmotheringTwoFunctor F)
include hF

/-- Fullness supplies a preimage of the given 2-cell and conservativity
ensures that this preimage is invertible. -/
theorem exists_iso {f g : X ⟶ Y} (α : F.map f ≅ F.map g) :
    ∃ β : f ≅ g, (F.mapFunctor X Y).mapIso β = α := by
  let L := F.mapFunctor X Y
  let : L.Full := (hF.locally X Y).full
  let : L.ReflectsIsomorphisms := (hF.locally X Y).reflectsIsomorphisms
  obtain ⟨b, hb⟩ := L.map_surjective (X := f) (Y := g) α.hom
  have : IsIso (L.map b) := hb.symm ▸ α.isIso_hom
  have : IsIso b := isIso_of_reflects_iso b L
  exact ⟨asIso b, Iso.ext hb⟩

/-- Lift both specified isomorphisms on two fixed 1-cells. -/
theorem liftPair {f : X ⟶ Y} {g : Y ⟶ X}
    (η : 𝟙 (F.obj X) ≅ F.map f ≫ F.map g) (ε : F.map g ≫ F.map f ≅ 𝟙 (F.obj Y)) :
    Nonempty (EquivalenceLift F η ε f g) := by
  obtain ⟨η₀, hη⟩ := hF.exists_iso (f := 𝟙 X) (g := f ≫ g)
    (F.mapId X ≪≫ η ≪≫ (F.mapComp f g).symm)
  obtain ⟨ε₀, hε⟩ := hF.exists_iso (f := g ≫ f) (g := 𝟙 Y)
    (F.mapComp g f ≪≫ ε ≪≫ (F.mapId Y).symm)
  exact ⟨rfl, rfl, η₀, ε₀, by simpa using hη, by simpa using hε⟩

/-- Lift the inverse and both supplied isomorphisms for a fixed forward arrow. -/
theorem reflectsEquivalenceData {f : X ⟶ Y} {g' : F.obj Y ⟶ F.obj X}
    (η : 𝟙 (F.obj X) ≅ F.map f ≫ g') (ε : g' ≫ F.map f ≅ 𝟙 (F.obj Y)) :
    ∃ g : Y ⟶ X, Nonempty (EquivalenceLift F η ε f g) := by
  obtain ⟨g, hg⟩ := (hF.locally Y X).surjective g'
  change F.map g = g' at hg
  subst g'
  exact ⟨g, hF.liftPair η ε⟩

/-- Lift both arrows and the supplied isomorphisms between fixed endpoints. -/
theorem createsEquivalenceData {f' : F.obj X ⟶ F.obj Y} {g' : F.obj Y ⟶ F.obj X}
    (η : 𝟙 (F.obj X) ≅ f' ≫ g') (ε : g' ≫ f' ≅ 𝟙 (F.obj Y)) :
    ∃ (f : X ⟶ Y) (g : Y ⟶ X), Nonempty (EquivalenceLift F η ε f g) := by
  obtain ⟨f, hf⟩ := (hF.locally X Y).surjective f'
  change F.map f = f' at hf
  subst f'
  exact ⟨f, hF.reflectsEquivalenceData η ε⟩

end IsSmotheringTwoFunctor

/-- A pair of adjunctions on the same arrows with the same unit
has the same counit, by the left triangle and injectivity of mates. -/
theorem counit_eq_of_unit_eq {f : X ⟶ Y} {g : Y ⟶ X}
    (a b : Bicategory.Adjunction f g) (h : a.unit = b.unit) :
    a.counit = b.counit := by
  apply (a.homEquiv₁ (g := f) (h := 𝟙 Y)).symm.injective
  rw [Bicategory.Adjunction.homEquiv₁_symm_apply, Bicategory.Adjunction.homEquiv₁_symm_apply]
  have t := a.left_triangle.trans b.left_triangle.symm
  simp [leftZigzag, bicategoricalComp, ← h] at t
  exact congrArg ((λ_ f).inv ≫ ·) t

omit [Strict D] in
private theorem equivalence_ext {a b : Bicategory.Equivalence X Y}
    (hf : a.hom = b.hom) (hg : a.inv = b.inv)
    (hu : HEq a.unit b.unit) (hc : HEq a.counit b.counit) : a = b := by
  cases a
  cases b
  cases hf
  cases hg
  cases hu
  cases hc
  rfl

/-- For an adjoint equivalence in the target, the adjointified lift
recovers the entire original equivalence under the 2-functor. -/
theorem EquivalenceLift.map_equivalence {e : Bicategory.Equivalence (F.obj X) (F.obj Y)}
    {f : X ⟶ Y} {g : Y ⟶ X} (s : EquivalenceLift F e.unit e.counit f g) :
    mapEquivalence F s.equivalence = e := by
  obtain ⟨f', g', η, ε, ht⟩ := e
  obtain ⟨hf, hg, η₀, ε₀, hη, _⟩ := s
  dsimp only at hf hg hη
  subst f' g'
  let d : Bicategory.Equivalence X Y := Bicategory.Equivalence.mkOfAdjointifyCounit η₀ ε₀
  have hu : (mapEquivalence F d).unit = η := by
    change (F.mapId X).symm ≪≫ (F.mapFunctor X X).mapIso η₀ ≪≫ F.mapComp f g = η
    rw [hη]
    apply Iso.ext
    change (F.mapId X).inv ≫ ((F.mapId X).hom ≫ η.hom ≫ 𝟙 _ ≫ (F.mapComp f g).inv) ≫
      (F.mapComp f g).hom = η.hom
    simp
  let e : Bicategory.Equivalence (F.obj X) (F.obj Y) := ⟨F.map f, F.map g, η, ε, ht⟩
  have hc : (mapEquivalence F d).counit = ε := Iso.ext
    (counit_eq_of_unit_eq (mapEquivalence F d).adj e.adj (congrArg Iso.hom hu))
  exact equivalence_ext (a := mapEquivalence F d) (b := e) rfl rfl (heq_of_eq hu) (heq_of_eq hc)

namespace IsSmotheringTwoFunctor

variable (hF : IsSmotheringTwoFunctor F)
include hF

/-- Reflect an equivalence while keeping the forward arrow fixed. -/
theorem reflectsEquivalence {f : X ⟶ Y} (e : Bicategory.Equivalence (F.obj X) (F.obj Y))
    (hf : F.map f = e.hom) :
    ∃ d : Bicategory.Equivalence X Y, d.hom = f ∧ mapEquivalence F d = e := by
  obtain ⟨f', g', η, ε, ht⟩ := e
  dsimp only at hf
  subst f'
  obtain ⟨g, ⟨s⟩⟩ := hF.reflectsEquivalenceData η ε
  exact ⟨s.equivalence, rfl, s.map_equivalence (e := ⟨_, _, η, ε, ht⟩)⟩

/-- Create an equivalence between any specified preimages of the endpoints. -/
theorem createsEquivalence (e : Bicategory.Equivalence (F.obj X) (F.obj Y)) :
    ∃ d : Bicategory.Equivalence X Y, mapEquivalence F d = e := by
  obtain ⟨f, g, ⟨s⟩⟩ := hF.createsEquivalenceData e.unit e.counit
  exact ⟨s.equivalence, s.map_equivalence⟩

end IsSmotheringTwoFunctor

end

namespace Slice

open HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K : InfinityCosmos C}
    {B : C} {p q : K.Slice B}

/-- Proposition 3.6.4(i). Isomorphisms over the base lift on the original
strict triangles. Their adjointification is a fibered equivalence. -/
theorem exists_fiberedEquivalence (f : p ⟶ q) (g : q ⟶ p)
    (η : 𝟙 (asObj p) ≅ asMap (ofHom f) ≫ asMap (ofHom g))
    (ε : asMap (ofHom g) ≫ asMap (ofHom f) ≅ 𝟙 (asObj q)) :
    ∃ (η₀ : 𝟙 (of p) ≅ ofHom f ≫ ofHom g) (ε₀ : ofHom g ≫ ofHom f ≅ 𝟙 (of q)),
      ((comparisonTwoFunctor K B).mapFunctor (of p) (of p)).mapIso η₀ = η ∧
      ((comparisonTwoFunctor K B).mapFunctor (of q) (of q)).mapIso ε₀ = ε ∧
      ∃ d : Bicategory.Equivalence (of p) (of q), d.hom = ofHom f ∧ d.inv = ofHom g ∧
        d = Bicategory.Equivalence.mkOfAdjointifyCounit η₀ ε₀ := by
  have h := (comparisonTwoFunctor_isSmothering K B).2.2
  obtain ⟨s⟩ := h.liftPair (f := ofHom f) (g := ofHom g) η ε
  refine ⟨s.unit, s.counit, ?_, ?_, s.equivalence, rfl, rfl, rfl⟩
  · rw [s.map_unit]
    change Iso.refl _ ≪≫ η ≪≫ Iso.refl _ ≪≫ Iso.refl _ = η
    simp
  · rw [s.map_counit]
    change Iso.refl _ ≪≫ Iso.refl _ ≪≫ ε ≪≫ Iso.refl _ = ε
    simp

/-- Any given adjoint equivalence in the strict slice is the image of an
adjoint equivalence of the enriched slice. -/
theorem createsFiberedEquivalence (e : Bicategory.Equivalence (asObj p) (asObj q)) :
    ∃ d : Bicategory.Equivalence (of p) (of q), mapEquivalence (comparisonTwoFunctor K B) d = e :=
  (comparisonTwoFunctor_isSmothering K B).2.2.createsEquivalence e

end Slice

end

end LeanFormalizations.InfinityCosmos
