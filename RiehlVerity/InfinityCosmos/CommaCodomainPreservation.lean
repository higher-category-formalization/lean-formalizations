module

public import RiehlVerity.InfinityCosmos.CommaCodomainLifting
import all RiehlVerity.InfinityCosmos.CommaCodomainLifting
public import RiehlVerity.InfinityCosmos.StrictCommaComparison

/-!
# Preservation of absolute right liftings through the codomain projection

[Elements, Exercise 3.6.iv](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=114).
Project the image of a lifting along the induced map of comma objects.
It is the image of its projection, as a right lift including its cell.
This extends Proposition 3.6.14 to the preservation test used in 4.4.12.

Mathlib [whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean)
and [strictness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean)
by Yuma Mizuno (copyright 2021, 2022),
[right lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L244-L329)
by Yuma Mizuno (copyright 2023),
[arrow equality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean)
by Markus Himmel (copyright 2020) and
[equality transports](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean)
by Reid Barton and Kim Morrison (copyright 2018).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.CommaCodomainLifting

private theorem mk_eq {M : Type*} [Bicategory M] {A B C : M} {f : B ⟶ A} {g : C ⟶ A}
    {r s : C ⟶ B} {ρ : r ≫ f ⟶ g} {σ : s ≫ f ⟶ g} (e : r = s)
    (w : Arrow.mk ρ = Arrow.mk σ) : RightLift.mk r ρ = RightLift.mk s σ := by
  cases e
  rw [(Arrow.mk_inj _ _).mp w]

open HomotopyTwoCategory

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]
  {A B C A' B' : D} (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A)
  (f' : B' ⟶ A') (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ a = b ≫ f')

local notation "P" => of (comma K f (𝟙 A))
local notation "q" => ofHom (commaP0 K f (𝟙 A))
local notation "p" => ofHom (commaP1 K f (𝟙 A))
local notation "p'" => ofHom (commaP1 K f' (𝟙 A'))
local notation "m" => commaMapStrict K f (𝟙 A) f' (𝟙 A') a a b
  (Eq.trans (Category.id_comp a) (Eq.symm (Category.comp_id a))) h
local notation "β" => eqToHom (congrArg ofHom h.symm)
local notation "γ" => eqToHom (CommaMap.fac₁ m)

local notation "q'" => ofHom (commaP0 K f' (𝟙 A'))
local notation "φ" => commaCell K f (𝟙 A)
local notation "φ'" => commaCell K f' (𝟙 A')

set_option backward.isDefEq.respectTransparency false in
private theorem cell :
    Arrow.mk ((m).hom ◁ φ') = Arrow.mk (φ ▷ ofHom a) := by
  have e := congrArg Arrow.mk
    (commaMapStrict_pastedCell K f (𝟙 A) f' (𝟙 A') a a b (by simp) h)
  simpa only [commaPastedCell, oplaxCommaCell, oplaxCospanPastedCell,
    Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom,
    ← Category.assoc, eqToHom_trans, Arrow.arrow_mk_eqToHom_comp,
    Arrow.arrow_mk_comp_eqToHom] using e

local notation "J" => CommaMap.hom m

set_option backward.isDefEq.respectTransparency false in
private theorem image_project {i : of C ⟶ P} {ε : i ≫ p ⟶ ofHom g} :
    RightLift.mk ((i ≫ q) ≫ ofHom b)
      ((α_ (i ≫ q) (ofHom b) (ofHom f')).hom ≫ (i ≫ q) ◁ β ≫
        (α_ (i ≫ q) (ofHom f) (ofHom a)).inv ≫
        down («q» := q) («p» := p) (f := ofHom f) φ ε ▷ ofHom a) =
    RightLift.mk ((i ≫ J) ≫ q') (down («q» := q') («p» := p') (f := ofHom f') φ'
      ((α_ i J p').hom ≫ i ◁ γ ≫ (α_ i p (ofHom a)).inv ≫ ε ▷ ofHom a)) := by
  apply mk_eq
  · rw [Strict.assoc, Strict.assoc, (m).fac₀]
  · obtain ⟨_, _, w⟩ := (Arrow.mk_eq_mk_iff _ _).mp (cell K f f' a b h)
    simp only [down, leg, paste, comp_whiskerLeft, w, whiskerLeft_comp,
      comp_whiskerRight, whisker_assoc, Strict.associator_eqToIso, Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc, Arrow.arrow_mk_eqToHom_comp]

/-- Preservation of the projection of any absolute lifting through p₁
is equivalent to preservation of that lifting by the induced comma square.
The left cell is the pasted projection of 3.6.14 followed by the square. -/
theorem preserves_project_iff {i : of C ⟶ P} {ε : i ≫ p ⟶ ofHom g}
    (H : RightLift.IsAbsKan (RightLift.mk i ε)) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk ((i ≫ q) ≫ ofHom b)
      ((α_ (i ≫ q) (ofHom b) (ofHom f')).hom ≫ (i ≫ q) ◁ β ≫
        (α_ (i ≫ q) (ofHom f) (ofHom a)).inv ≫
        ((((α_ i q (ofHom f)).hom ≫ i ◁ φ ≫ (α_ i p (𝟙 (of A))).inv) ≫
          (ρ_ (i ≫ p)).hom) ≫ ε) ▷ ofHom a))) ↔
    Nonempty (RightLift.IsAbsKan (RightLift.mk (i ≫ J)
      ((α_ i J p').hom ≫ i ◁ γ ≫ (α_ i p (ofHom a)).inv ≫ ε ▷ ofHom a))) := by
  have := isIso K f g H.isKan
  let τ : (i ≫ J) ≫ p' ⟶ ofHom (g ≫ a) :=
    (α_ i J p').hom ≫ i ◁ γ ≫ (α_ i p (ofHom a)).inv ≫ ε ▷ ofHom a
  have : IsIso τ := by
    change IsIso ((α_ i J p').hom ≫ i ◁ γ ≫ (α_ i p (ofHom a)).inv ≫ ε ▷ ofHom a)
    infer_instance
  erw [image_project K f g f' a b h (ε := ε)]
  constructor
  · rintro ⟨H'⟩
    exact promote K f' (g ≫ a) (i := i ≫ J) (ε := τ) H'
  · rintro ⟨H'⟩
    have H'' := project K f' (g ≫ a) (i := i ≫ J) (ε := τ) H'
    erw [← Category.assoc _ (ρ_ _).hom τ] at H''
    exact H''


set_option backward.isDefEq.respectTransparency false in
/-- Exercise 3.6.iv. Take any name of ρ as in Proposition 3.6.14.
The two tests use the actual images of the specified cells. -/
theorem preserves_named_iff {r : of C ⟶ of B} {ρ : r ≫ ofHom f ⟶ ofHom g}
    (x : CommaMap K f (𝟙 A) r (ofHom g))
    (w : commaPastedCell K f (𝟙 A) r (ofHom g) x = ρ ≫ (ρ_ (ofHom g)).inv)
    (H : RightLift.IsAbsKan (RightLift.mk x.hom (eqToHom x.fac₁))) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk (r ≫ ofHom b)
      ((α_ r (ofHom b) (ofHom f')).hom ≫ r ◁ β ≫
        (α_ r (ofHom f) (ofHom a)).inv ≫ ρ ▷ ofHom a))) ↔
    Nonempty (RightLift.IsAbsKan (RightLift.mk (x.hom ≫ J)
      ((α_ x.hom J p').hom ≫ x.hom ◁ γ ≫ (α_ x.hom p (ofHom a)).inv ≫
        eqToHom x.fac₁ ▷ ofHom a))) := by
  obtain ⟨i, rfl, e⟩ := x
  have he : ρ = down («q» := q) («p» := p) (f := ofHom f) φ (eqToHom e) := by
    apply (Arrow.mk_inj _ _).mp
    have t := congrArg Arrow.mk w
    simp only [commaPastedCell, Strict.rightUnitor_eqToIso, eqToIso.inv,
      Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom] at t
    simp only [down, leg, paste, Strict.associator_eqToIso, Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
    exact t.symm
  rw [he]
  exact preserves_project_iff K f g f' a b h (i := i) (ε := eqToHom e) H

end LeanFormalizations.InfinityCosmos.CommaCodomainLifting
