module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import RiehlVerity.InfinityCosmos.CommaWeakUniversalProperty

/-!
# The two mates of a square

[Riehl–Verity, Elements B.3.iii](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=444).
Given α : r ≫ f' ⟶ f ≫ r', the vertical adjunctions transpose it forwards,
the horizontal adjunctions backwards. Starting with the horizontal mate
and transposing twice thus gives the vertical mate. This identifies their
isomorphisms via conjugation under the composite adjunctions. For the
application in 5.3.6 one can test on the legs of a comma object.

Uses the [iterated mate and conjugate isomorphism equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L578-L663)
by Yuma Mizuno and Joël Riou (copyright (c) 2025 Yuma Mizuno).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.TwoMates

section

variable {M : Type u} [Bicategory.{w, v} M] {A A' B B' : M}
  {f : B ⟶ A} {g : A ⟶ B} {f' : B' ⟶ A'} {g' : A' ⟶ B'}
  {l : B' ⟶ B} {r : B ⟶ B'} {l' : A' ⟶ A} {r' : A ⟶ A'}
  (a : f ⊣ g) (b : f' ⊣ g') (c : l ⊣ r) (d : l' ⊣ r') (α : r ≫ f' ⟶ f ≫ r')

local notation "V" => Bicategory.mateEquiv a b α
local notation "H" => Equiv.symm (Bicategory.mateEquiv c d) α

/-- The actual horizontal and vertical mates are conjugate, whether or not
the original 2-cell is invertible. -/
theorem conjugate :
    Bicategory.conjugateEquiv (c.comp a) (b.comp d) H = V := by
  rw [← Bicategory.iterated_mateEquiv_conjugateEquiv, Equiv.apply_symm_apply]

/-- Exercise B.3.iii, in an arbitrary bicategory. -/
theorem isIso_iff : IsIso V ↔ IsIso H := by
  rw [← conjugate a b c d α]
  constructor
  · intro h
    exact Bicategory.conjugateEquiv_of_iso (c.comp a) (b.comp d) H
  · intro h
    infer_instance

/-- The comparison identifies the isomorphisms themselves, including
their specified inverses. -/
theorem conjugate_iso (h : IsIso H) :
    letI : IsIso V := (isIso_iff a b c d α).mpr h
    Bicategory.conjugateIsoEquiv (c.comp a) (b.comp d) (asIso H) = asIso V := by
  let : IsIso V := (isIso_iff a b c d α).mpr h
  exact Iso.ext (conjugate a b c d α)

end

open HomotopyTwoCategory

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {X Y Z B B' A' : D}
    (K : InfinityCosmos D) (s : X ⟶ Z) (t : Y ⟶ Z)
variable {f : of B ⟶ of (comma K s t)} {g : of (comma K s t) ⟶ of B}
    {f' : of B' ⟶ of A'} {g' : of A' ⟶ of B'}
    {l : of B' ⟶ of B} {r : of B ⟶ of B'}
    {l' : of A' ⟶ of (comma K s t)} {r' : of (comma K s t) ⟶ of A'}
    (a : Bicategory.Adjunction f g) (b : Bicategory.Adjunction f' g')
    (c : Bicategory.Adjunction l r) (d : Bicategory.Adjunction l' r') (α : r ≫ f' ⟶ f ≫ r')

/-- The test used in the proof of Elements 5.3.6. When the horizontal mate
lands in a comma object, its two projections detect invertibility of the
vertical mate, even though the latter need not land in a comma object. -/
theorem comma_iff :
    IsIso (Bicategory.mateEquiv a b α) ↔
      IsIso (((Bicategory.mateEquiv c d).symm α) ▷ ofHom (commaP0 K s t)) ∧
      IsIso (((Bicategory.mateEquiv c d).symm α) ▷ ofHom (commaP1 K s t)) :=
  (isIso_iff a b c d α).trans
    ⟨fun _h ↦ ⟨inferInstance, inferInstance⟩,
      fun h ↦ comma_twoCellConservativity K s t ((Bicategory.mateEquiv c d).symm α) h.1 h.2⟩

end LeanFormalizations.InfinityCosmos.TwoMates
