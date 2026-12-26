module

public import RiehlVerity.InfinityCosmos.AbsoluteLiftingRestriction
public import RiehlVerity.InfinityCosmos.CommaClassification
public import RiehlVerity.InfinityCosmos.CommaRepresentation
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The comma map associated to a right lifting cell

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Theorem 3.5.3, equation (3.5.4), p. 83](https://math.jhu.edu/~eriehl/elements.pdf#page=97)
and [the pasting calculation, p. 85](https://math.jhu.edu/~eriehl/elements.pdf#page=99).
A right lifting cell induces a map from the right representation of its lift to the
target comma object over the ordered product. On maps with specified projections,
composition with this map implements the right lifting factorization.

We use Mathlib's
[right lifts and their restrictions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L342-L399)
by Yuma Mizuno (copyright (c) 2023 Yuma Mizuno),
[whiskering, associators and unitors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L61-L112)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno),
[strictness laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L78)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno), and
[coherence tactics](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Tactic/CategoryTheory/Bicategory/Basic.lean#L42-L57)
by Yuma Mizuno (copyright (c) 2024 Yuma Mizuno).
We also use
[arrow objects and their injectivity at fixed endpoints](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L50-L102)
and [transport of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L145-L160)
by Markus Himmel (copyright (c) 2020 Markus Himmel),
[isomorphisms from endpoint equalities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L205-L215)
by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton),
[binary product projections and extensionality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L50-L104)
by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison),
[quotient representatives](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Quot.lean#L359-L380)
by Johannes Hölzl (copyright (c) 2017 Johannes Hölzl), and the
[inverse law for an equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Defs.lean#L247)
by Leonardo de Moura and Mario Carneiro (copyright (c) 2015 Microsoft Corporation).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Bicategory Limits SimplicialCategory
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory AbsoluteLifting

private theorem whiskerLeft_rightFactor {L : Type*} [Bicategory L]
    {A B C X Y : L} {f : B ⟶ A} {g : C ⟶ A} {r : C ⟶ B}
    (ρ : r ≫ f ⟶ g) (a : Y ⟶ X) (b : X ⟶ B) (c : X ⟶ C)
    (β : b ≫ 𝟙 B ⟶ c ≫ r) :
    a ◁ rightFactor (RightLift.mk r ρ) c b ((ρ_ b).inv ≫ β) =
      (α_ a b f).inv ≫ rightFactor (RightLift.mk r ρ) (a ≫ c) (a ≫ b)
        ((ρ_ (a ≫ b)).inv ≫ (α_ a b (𝟙 B)).hom ≫ (a ◁ β) ≫ (α_ a c r).inv) ≫
        (α_ a c g).hom := by
  simp only [rightFactor, RightLift.whisker_counit]
  bicategory

private theorem arrow_mk_whiskerLeft_rightFactor {L : Type*} [Bicategory L] [Bicategory.Strict L]
    {A B C X Y : L} {f : B ⟶ A} {g : C ⟶ A} {r : C ⟶ B}
    (ρ : r ≫ f ⟶ g) (a : Y ⟶ X) (b : X ⟶ B) (c : X ⟶ C)
    (β : b ≫ 𝟙 B ⟶ c ≫ r) :
    Arrow.mk (a ◁ rightFactor (RightLift.mk r ρ) c b ((ρ_ b).inv ≫ β)) =
      Arrow.mk (rightFactor (RightLift.mk r ρ) (a ≫ c) (a ≫ b)
        ((ρ_ (a ≫ b)).inv ≫ (α_ a b (𝟙 B)).hom ≫ (a ◁ β) ≫ (α_ a c r).inv)) := by
  simp only [whiskerLeft_rightFactor, Bicategory.Strict.associator_eqToIso, eqToIso.hom,
    eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]

private theorem arrow_mk_rightFactor_congr {L : Type*} [Bicategory L]
    {A B C X : L} {f : B ⟶ A} {g : C ⟶ A} {r : C ⟶ B}
    (ρ : r ≫ f ⟶ g) {b b' : X ⟶ B} {c c' : X ⟶ C}
    {β : b ≫ 𝟙 B ⟶ c ≫ r} {β' : b' ≫ 𝟙 B ⟶ c' ≫ r}
    (hb : b = b') (hc : c = c') (hβ : Arrow.mk β = Arrow.mk β') :
    Arrow.mk (rightFactor (RightLift.mk r ρ) c b ((ρ_ b).inv ≫ β)) =
      Arrow.mk (rightFactor (RightLift.mk r ρ) c' b' ((ρ_ b').inv ≫ β')) := by
  subst b' c'
  rw [(Arrow.mk_inj _ _).1 hβ]

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B C X : D}
variable (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A) (r : C ⟶ B)
variable (ρ : ofHom r ≫ ofHom f ⟶ ofHom g)

local notation "p₀" => ofHom (commaP0 K (𝟙 B) r)
local notation "p₁" => ofHom (commaP1 K (𝟙 B) r)
local notation "φ" => rightRepresentationCell K r

private theorem arrow_mk_commaPastedCell {s : of X ⟶ of B} {t : of X ⟶ of C}
    (a : CommaMap K f g s t) :
    Arrow.mk (commaPastedCell K f g s t a) = Arrow.mk (a.hom ◁ commaCell K f g) := by
  rw [commaPastedCell, Arrow.arrow_mk_eqToHom_comp]
  exact Arrow.arrow_mk_comp_eqToHom (a.hom ◁ commaCell K f g) _

/-- The triangular cell of the right representation pasted with the given right lifting cell. -/
@[expose] noncomputable def rightLiftingCommaCell : p₀ ≫ ofHom f ⟶ p₁ ≫ ofHom g :=
  rightFactor (RightLift.mk (ofHom r) ρ) p₁ p₀ φ

/-- The pasting of equation (3.5.4), with its associator displayed. -/
theorem rightLiftingCommaCell_eq :
    rightLiftingCommaCell K f g r ρ =
      (φ ▷ ofHom f) ≫ (α_ p₁ (ofHom r) (ofHom f)).hom ≫ (p₁ ◁ ρ) := by
  rfl

/-- A chosen map of comma objects realizing equation (3.5.4), with both strict projections. -/
noncomputable def rightLiftingCommaMap : CommaMap K f g p₀ p₁ :=
  ((commaClassification K f g p₀ p₁).symm (rightLiftingCommaCell K f g r ρ)).out

/-- Pulling the target comma cone back along the chosen map gives the pasted cell,
with the endpoints transported along the two projection equalities. -/
@[simp] theorem rightLiftingCommaMap_pastedCell :
    commaPastedCell K f g p₀ p₁ (rightLiftingCommaMap K f g r ρ) =
      rightLiftingCommaCell K f g r ρ := by
  rw [← commaClassification_mk, rightLiftingCommaMap, Quotient.out_eq, Equiv.apply_symm_apply]

/-- Before endpoint transport, the two pastings give the same arrow object. -/
theorem rightLiftingCommaMap_whisker :
    Arrow.mk ((rightLiftingCommaMap K f g r ρ).hom ◁ commaCell K f g) =
      Arrow.mk (rightLiftingCommaCell K f g r ρ) :=
  (arrow_mk_commaPastedCell K f g _).symm.trans
    (congrArg Arrow.mk (rightLiftingCommaMap_pastedCell K f g r ρ))

/-- The chosen map is a morphism in the enriched slice over the ordered product `C × B`. -/
@[expose] noncomputable def rightLiftingCommaSliceHom :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    rightRepresentation K r ⟶ commaSlice K f g := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  let y := rightLiftingCommaMap K f g r ρ
  let m : comma K (𝟙 B) r ⟶ comma K f g := y.hom
  refine Slice.homMk m ?_
  change m ≫ commaProjection K f g = commaProjection K (𝟙 B) r
  rw [commaProjection_eq_prod_lift K f g, commaProjection_eq_prod_lift K (𝟙 B) r]
  apply prod.hom_ext (X := C) (Y := B)
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst]
    exact y.fac₁
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd]
    exact y.fac₀

/-- The slice morphism has the chosen comma map as its underlying map. -/
@[simp] theorem rightLiftingCommaSliceHom_left :
    (rightLiftingCommaSliceHom K f g r ρ).left = (rightLiftingCommaMap K f g r ρ).hom :=
  rfl

variable {b : of X ⟶ of B} {c : of X ⟶ of C}
variable (a : CommaMap K (𝟙 B) r b c)
variable (y : CommaMap K f g (ofHom (commaP0 K (𝟙 B) r)) (ofHom (commaP1 K (𝟙 B) r)))

/-- Compose a test map into the right representation with a map over the same projections. -/
@[expose] noncomputable def rightLiftingCommaMapComp : CommaMap K f g b c where
  hom := a.hom ≫ y.hom
  fac₀ := by rw [Bicategory.Strict.assoc, y.fac₀, a.fac₀]
  fac₁ := by rw [Bicategory.Strict.assoc, y.fac₁, a.fac₁]

/-- Pasting the actual composite with any realization of (3.5.4) computes right factorization
on the classified test cell, after removing the identity leg by the right unitor. -/
theorem rightLiftingCommaMapComp_pastedCell_of_realization
    (hy : commaPastedCell K f g p₀ p₁ y = rightLiftingCommaCell K f g r ρ) :
    commaPastedCell K f g b c (rightLiftingCommaMapComp K f g r a y) =
      rightFactor (RightLift.mk (ofHom r) ρ) c b ((ρ_ b).inv ≫ commaPastedCell K (𝟙 B) r b c a) := by
  apply (Arrow.mk_inj _ _).1
  rw [arrow_mk_commaPastedCell]
  change Arrow.mk ((a.hom ≫ y.hom) ◁ commaCell K f g) = _
  have hy' : Arrow.mk (y.hom ◁ commaCell K f g) = Arrow.mk (rightLiftingCommaCell K f g r ρ) :=
    (arrow_mk_commaPastedCell K f g y).symm.trans (congrArg Arrow.mk hy)
  rw [Bicategory.comp_whiskerLeft]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  let whisker (δ : Arrow (of (comma K (𝟙 B) r) ⟶ of A)) := Arrow.mk (a.hom ◁ δ.hom)
  refine (congrArg whisker hy').trans ?_
  change Arrow.mk (a.hom ◁ rightFactor (RightLift.mk (ofHom r) ρ) p₁ p₀
    ((ρ_ p₀).inv ≫ commaCell K (𝟙 B) r)) = _
  refine (arrow_mk_whiskerLeft_rightFactor ρ a.hom p₀ p₁ (commaCell K (𝟙 B) r)).trans ?_
  apply arrow_mk_rightFactor_congr ρ a.fac₀ a.fac₁
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  exact (arrow_mk_commaPastedCell K (𝟙 B) r a).symm

/-- Composition with the chosen map of equation (3.5.4) implements right factorization. -/
theorem rightLiftingCommaMapComp_pastedCell :
    commaPastedCell K f g b c (rightLiftingCommaMapComp K f g r a (rightLiftingCommaMap K f g r ρ)) =
      rightFactor (RightLift.mk (ofHom r) ρ) c b ((ρ_ b).inv ≫ commaPastedCell K (𝟙 B) r b c a) :=
  rightLiftingCommaMapComp_pastedCell_of_realization K f g r ρ a _
    (rightLiftingCommaMap_pastedCell K f g r ρ)

end LeanFormalizations.InfinityCosmos
