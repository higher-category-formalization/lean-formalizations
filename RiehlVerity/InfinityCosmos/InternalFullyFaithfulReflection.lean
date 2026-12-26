module

public import RiehlVerity.InfinityCosmos.InternalConeRestriction
public import RiehlVerity.InfinityCosmos.InternalPowerFullyFaithful
import Mathlib.CategoryTheory.Bicategory.EqToHom

/-!
# Reflection of internally indexed limits and colimits

Riehl–Verity, [*Elements of ∞-Category Theory*, Proposition 2.4.7](https://math.jhu.edu/~eriehl/elements.pdf#page=75),
for internal indexing in a cartesian closed ∞-cosmos. The constant-diagram square
commutes with the fixed-exponent action. Fully faithful postcomposition along its
horizontal sides transfers bijectivity of the factorization maps for the specified
image cell to those of the original cell at every parameter.

The proof uses the existing
[internal cone and cocone definitions](https://github.com/higher-category-formalization/lean-formalizations/blob/d0d7c299d8daefe68c1049b5176d9add12dc86a2/LeanFormalizations/InfinityCosmos/InternalConeRestriction.lean)
and [full faithfulness of internal powers](https://github.com/higher-category-formalization/lean-formalizations/blob/d0d7c299d8daefe68c1049b5176d9add12dc86a2/LeanFormalizations/InfinityCosmos/InternalPowerFullyFaithful.lean).

We use these Mathlib APIs.

* Yuma Mizuno (copyright (c) 2021) gives the
  [composition laws for whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L77-L110),
  [whiskering coherence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L335-L357)
  and [postcomposition functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L476-L480).
  Yuma Mizuno (copyright (c) 2022) gives the
  [strict bicategory laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L78).
  Robin Carlier (copyright (c) 2025) gives
  [congruence for right whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/EqToHom.lean#L110-L115).
* Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton) give
  [composition of equality transports](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L38-L62).
  Yury Kudryashov (copyright (c) 2019) gives
  [transport by isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/HomCongr.lean#L39-L50).
* Kim Morrison (copyright (c) 2018) gives
  [bijectivity on morphisms for fully faithful functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L168-L176).
  Johannes Hölzl and Mario Carneiro (copyright (c) 2016 Johannes Hölzl) give
  [cancellation of bijections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Function/Basic.lean#L355-L357).
* Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison) give the
  [identity and composition laws for product maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L158-L186).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Bicategory SimplicialCategory

universe u v w

namespace LeanFormalizations.InfinityCosmos

namespace AbsoluteLifting

variable {M : Type u} [Bicategory.{w, v} M] [Strict M]
    {A B A' B' D X : M} {p : A ⟶ A'} {q : B ⟶ B'} {f : A ⟶ B} {G : A' ⟶ B'}

/-- The summit endpoint of a lifting cell can be transported around the square. -/
theorem squareImageBase (e : p ≫ G = f ≫ q) (s : D ⟶ A) :
    (s ≫ f) ≫ q = (s ≫ p) ≫ G :=
  (Strict.assoc s f q).trans ((congrArg (s ≫ ·) e.symm).trans (Strict.assoc s p G).symm)

private theorem rightFactor_square (e : p ≫ G = f ≫ q)
    {d : D ⟶ A'} {s : D ⟶ A} (ρ : s ≫ p ⟶ d)
    (h : X ⟶ D) (k : X ⟶ A) (β : k ⟶ h ≫ s) :
    rightFactor (RightLift.mk (s ≫ f) (eqToHom (squareImageBase e s) ≫ ρ ▷ G))
        h (k ≫ f) (β ▷ f ≫ eqToHom (Strict.assoc h s f)) =
      eqToHom (squareImageBase e k) ≫ (rightFactor (RightLift.mk s ρ) h k β) ▷ G ≫
        eqToHom (Strict.assoc h d G) := by
  change (β ▷ f ≫ eqToHom (Strict.assoc h s f)) ▷ q ≫
      ((α_ h (s ≫ f) q).hom ≫ h ◁ (eqToHom (squareImageBase e s) ≫ ρ ▷ G)) =
    eqToHom (squareImageBase e k) ≫ (β ▷ p ≫ ((α_ h s p).hom ≫ h ◁ ρ)) ▷ G ≫
      eqToHom (Strict.assoc h d G)
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [whiskerRight_comp_symm_assoc β f q, whiskerRight_congr e.symm β,
    whiskerRight_comp_symm_assoc β p G, whisker_assoc_symm h ρ G]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
    whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc]

private theorem leftFactor_square (e : p ≫ G = f ≫ q)
    {d : D ⟶ A'} {s : D ⟶ A} (η : d ⟶ s ≫ p)
    (h : X ⟶ D) (k : X ⟶ A) (β : h ≫ s ⟶ k) :
    leftFactor (LeftLift.mk (s ≫ f) (η ▷ G ≫ eqToHom (squareImageBase e s).symm))
        h (k ≫ f) (eqToHom (Strict.assoc h s f).symm ≫ β ▷ f) =
      eqToHom (Strict.assoc h d G).symm ≫ (leftFactor (LeftLift.mk s η) h k β) ▷ G ≫
        eqToHom (squareImageBase e k).symm := by
  change (h ◁ (η ▷ G ≫ eqToHom (squareImageBase e s).symm) ≫ (α_ h (s ≫ f) q).inv) ≫
      (eqToHom (Strict.assoc h s f).symm ≫ β ▷ f) ▷ q =
    eqToHom (Strict.assoc h d G).symm ≫ ((h ◁ η ≫ (α_ h s p).inv) ≫ β ▷ p) ▷ G ≫
      eqToHom (squareImageBase e k).symm
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [whiskerRight_comp_symm β f q, whiskerRight_congr e.symm β,
    whiskerRight_comp_symm_assoc β p G, whisker_assoc_symm h η G]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
    whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- A strict square with representably fully faithful horizontal maps reflects the
absolute right lifting property of the specified cell. -/
theorem reflectRightOfFullyFaithfulSquare (e : p ≫ G = f ≫ q)
    (hf : ∀ X : M, Nonempty (postcomp X f).FullyFaithful)
    (hG : ∀ X : M, Nonempty (postcomp X G).FullyFaithful)
    {d : D ⟶ A'} {s : D ⟶ A} (ρ : s ≫ p ⟶ d)
    (H : Nonempty (RightLift.IsAbsKan
      (RightLift.mk (s ≫ f) (eqToHom (squareImageBase e s) ≫ ρ ▷ G)))) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk s ρ)) := by
  apply (isAbsKan_iff_bijective_rightFactor _).2
  intro X h k
  obtain ⟨hf⟩ := hf X
  obtain ⟨hG⟩ := hG X
  let top := rightFactor (RightLift.mk s ρ) h k
  let bottom := rightFactor
    (RightLift.mk (s ≫ f) (eqToHom (squareImageBase e s) ≫ ρ ▷ G)) h (k ≫ f)
  -- Compare test cells by postcomposing with f and factorized cells by postcomposing with G.
  let source := Iso.homCongr (Iso.refl (k ≫ f)) (eqToIso (Strict.assoc h s f)) ∘
    (postcomp X f).map (X := k) (Y := h ≫ s)
  let target := Iso.homCongr (eqToIso (squareImageBase e k).symm)
    (eqToIso (Strict.assoc h d G)) ∘ (postcomp X G).map (X := k ≫ p) (Y := h ≫ d)
  have commutes : bottom ∘ source = target ∘ top := by
    funext β
    change bottom (source β) = target (top β)
    dsimp only [source, target, Function.comp]
    simpa only [top, bottom, Iso.homCongr_apply, postcomp_map,
      Iso.refl_inv, eqToIso.hom, eqToIso.inv, Category.id_comp] using
      rightFactor_square e ρ h k β
  have hbottom : Function.Bijective bottom :=
    (isAbsKan_iff_bijective_rightFactor _).1 H X h (k ≫ f)
  have hsource : Function.Bijective source := (Equiv.bijective _).comp (hf.map_bijective _ _)
  have htarget : Function.Bijective target := (Equiv.bijective _).comp (hG.map_bijective _ _)
  exact (htarget.of_comp_iff' top).1 (commutes ▸ hbottom.comp hsource)

/-- A strict square with representably fully faithful horizontal maps reflects the
absolute left lifting property of the specified cell. -/
theorem reflectLeftOfFullyFaithfulSquare (e : p ≫ G = f ≫ q)
    (hf : ∀ X : M, Nonempty (postcomp X f).FullyFaithful)
    (hG : ∀ X : M, Nonempty (postcomp X G).FullyFaithful)
    {d : D ⟶ A'} {s : D ⟶ A} (η : d ⟶ s ≫ p)
    (H : Nonempty (LeftLift.IsAbsKan
      (LeftLift.mk (s ≫ f) (η ▷ G ≫ eqToHom (squareImageBase e s).symm)))) :
    Nonempty (LeftLift.IsAbsKan (LeftLift.mk s η)) := by
  apply (isAbsKan_iff_bijective_leftFactor _).2
  intro X h k
  obtain ⟨hf⟩ := hf X
  obtain ⟨hG⟩ := hG X
  let top := leftFactor (LeftLift.mk s η) h k
  let bottom := leftFactor
    (LeftLift.mk (s ≫ f) (η ▷ G ≫ eqToHom (squareImageBase e s).symm)) h (k ≫ f)
  let source := Iso.homCongr (eqToIso (Strict.assoc h s f)) (Iso.refl (k ≫ f)) ∘
    (postcomp X f).map (X := h ≫ s) (Y := k)
  let target := Iso.homCongr (eqToIso (Strict.assoc h d G))
    (eqToIso (squareImageBase e k).symm) ∘ (postcomp X G).map (X := h ≫ d) (Y := k ≫ p)
  have commutes : bottom ∘ source = target ∘ top := by
    funext β
    change bottom (source β) = target (top β)
    dsimp only [source, target, Function.comp]
    simpa only [top, bottom, Iso.homCongr_apply, postcomp_map,
      Iso.refl_hom, eqToIso.hom, eqToIso.inv, Category.comp_id] using
      leftFactor_square e η h k β
  have hbottom : Function.Bijective bottom :=
    (isAbsKan_iff_bijective_leftFactor _).1 H X h (k ≫ f)
  have hsource : Function.Bijective source := (Equiv.bijective _).comp (hf.map_bijective _ _)
  have htarget : Function.Bijective target := (Equiv.bijective _).comp (hG.map_bijective _ _)
  exact (htarget.of_comp_iff' top).1 (commutes ▸ hbottom.comp hsource)

end AbsoluteLifting

namespace InternalFullyFaithfulReflection

noncomputable section

open AbsoluteLifting HomotopyTwoCategory InternalConeRestriction InternalDiagramRestriction
  InternalPowerFullyFaithful

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasBinaryProducts C]
    {K : InfinityCosmos C} (S : CartesianClosed K) {T : C} (hT : IsTerminal T)
    {A B J : C} {D : HomotopyTwoCategory C}

/-- The fixed-exponent map on ordinary morphisms between internal diagram objects. -/
abbrev powerMap (J : C) (f : A ⟶ B) : diagrams S J A ⟶ diagrams S J B :=
  (underlyingFunctor (S.fixedExponent J)).map f

/-- The fixed-exponent map as a 1-cell of the homotopy 2-category. -/
abbrev powerMap₂ (J : C) (f : A ⟶ B) : of (diagrams S J A) ⟶ of (diagrams S J B) :=
  ofHom (powerMap S J f)

/-- Taking a constant diagram commutes with the fixed-exponent map. -/
theorem constant_powerMap (J : C) (f : A ⟶ B) :
    constant S hT J A ≫ powerMap S J f = f ≫ constant S hT J B := by
  apply ((S.exponential J B).homEquiv A).injective
  have hmap : prod.map (constant S hT J A) (𝟙 J) ≫ prod.map (powerMap S J f) (𝟙 J) =
      prod.map (constant S hT J A ≫ powerMap S J f) (𝟙 J) := by
    rw [prod.map_map, Category.comp_id]
  have hpower : powerMap S J f = (S.exponential J A).action (S.exponential J B) (𝟙 J) f :=
    SimplicialExponential.fixedExponent_map (S.exponential J) f
  have heval : prod.map (powerMap S J f) (𝟙 J) ≫ (S.exponential J B).eval =
      (S.exponential J A).eval ≫ f := by
    rw [hpower, SimplicialExponential.action_evaluate, prod.map_id_id, Category.id_comp]
  have hconstant := constant_evaluate S hT J A (𝟙 A)
  rw [Category.id_comp, Category.comp_id] at hconstant
  rw [constant_evaluate S hT J B f, SimplicialExponential.homEquiv_apply, ← hmap,
    Category.assoc, heval, ← Category.assoc, ← SimplicialExponential.homEquiv_apply,
    hconstant]

/-- The constant-diagram square in the homotopy 2-category. -/
theorem constant_powerMap₂ (J : C) (f : A ⟶ B) :
    constant₂ S hT J A ≫ powerMap₂ S J f = ofHom f ≫ constant₂ S hT J B :=
  constant_powerMap S hT J f

/-- The comparison between the two constant families at the image summit. -/
theorem imageBase (f : A ⟶ B) (s : D ⟶ of A) :
    (s ≫ ofHom f) ≫ constant₂ S hT J B = (s ≫ constant₂ S hT J A) ≫ powerMap₂ S J f :=
  squareImageBase (constant_powerMap₂ S hT J f) s

/-- The image cone is right-whiskered by the fixed-exponent map and transported
at the constant-family source. -/
def mapCone (f : A ⟶ B) {d : D ⟶ of (diagrams S J A)} {s : D ⟶ of A}
    (ρ : s ≫ constant₂ S hT J A ⟶ d) :
    (s ≫ ofHom f) ≫ constant₂ S hT J B ⟶ d ≫ powerMap₂ S J f :=
  eqToHom (imageBase S hT f s) ≫ ρ ▷ powerMap₂ S J f

/-- The image cocone is right-whiskered by the fixed-exponent map and transported
at the constant-family target. -/
def mapCocone (f : A ⟶ B) {d : D ⟶ of (diagrams S J A)} {s : D ⟶ of A}
    (η : d ⟶ s ≫ constant₂ S hT J A) :
    d ≫ powerMap₂ S J f ⟶ (s ≫ ofHom f) ≫ constant₂ S hT J B :=
  η ▷ powerMap₂ S J f ≫ eqToHom (imageBase S hT f s).symm

/-- Elements 2.4.7 for an internal shape. A representably fully faithful map
reflects the limiting property of the specified cone. -/
theorem isLimit_of_mapCone (f : A ⟶ B)
    (hf : ∀ X : C, Nonempty (postcomp (of X) (ofHom f)).FullyFaithful)
    {d : D ⟶ of (diagrams S J A)} {s : D ⟶ of A}
    (ρ : s ≫ constant₂ S hT J A ⟶ d) (H : IsLimit S hT (mapCone S hT f ρ)) :
    IsLimit S hT ρ :=
  reflectRightOfFullyFaithfulSquare (constant_powerMap₂ S hT J f) hf
    (fun X ↦ fullyFaithful_fixedExponent S J f hf X) ρ H

/-- Elements 2.4.7 for an internal shape. A representably fully faithful map
reflects the colimiting property of the specified cocone. -/
theorem isColimit_of_mapCocone (f : A ⟶ B)
    (hf : ∀ X : C, Nonempty (postcomp (of X) (ofHom f)).FullyFaithful)
    {d : D ⟶ of (diagrams S J A)} {s : D ⟶ of A}
    (η : d ⟶ s ≫ constant₂ S hT J A) (H : IsColimit S hT (mapCocone S hT f η)) :
    IsColimit S hT η :=
  reflectLeftOfFullyFaithfulSquare (constant_powerMap₂ S hT J f) hf
    (fun X ↦ fullyFaithful_fixedExponent S J f hf X) η H

end

end InternalFullyFaithfulReflection

end LeanFormalizations.InfinityCosmos
