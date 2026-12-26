module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Data.Nat.Basic

/-!
# Inverse categories via identity-reflecting degree functors

Riehl--Verity, Elements of Infinity-Category Theory, Definition C.1.16
(author PDF p.462 / printed p.448). The actual degree takes values in the
opposite natural-number category and reflects literal identities, including
endpoint equality. Strict decrease for nonidentity arrows is equivalent.
No matching-object or Reedy-induction assertion is made here.
-/

@[expose] public section

open CategoryTheory Opposite

namespace LeanFormalizations.CategoryTheory.InverseDegree

universe u v

section Generic

variable {I : Type u} [Category.{v} I]

/-- An arrow literally equal to a transported identity, including its
source/target equality. -/
def IdentityArrow {a b : I} (f : a ⟶ b) : Prop :=
  ∃ h : a = b, f = eqToHom h

/-- The actual degree functor reflects identities, including identities
between definitionally different but equal endpoints. -/
def ReflectsIdentities (deg : I ⥤ ℕᵒᵖ) : Prop :=
  ∀ ⦃a b : I⦄ (f : a ⟶ b), IdentityArrow (deg.map f) → IdentityArrow f

/-- RV C.1.16, with no finiteness or skeletal hypothesis on the original
category. The degree is a functor into the actual opposite category of ℕ. -/
def IsInverseCategory (I : Type u) [Category.{v} I] : Prop :=
  ∃ deg : I ⥤ ℕᵒᵖ, ReflectsIdentities deg

/-- In the opposite natural-number poset, an actual arrow is an identity
precisely when its endpoints are equal. -/
theorem degreeIdentity_iff {n m : ℕᵒᵖ} (f : n ⟶ m) :
    IdentityArrow f ↔ n = m := by
  constructor
  · rintro ⟨h, _⟩
    exact h
  · intro h
    exact ⟨h, Subsingleton.elim _ _⟩

/-- Actual identity reflection is precisely the strict lowering of degree on
every nonidentity arrow. The weak inequality comes from the original
morphism of the opposite poset, not an additional degree law. -/
theorem reflectsIdentities_iff_strictDrop (deg : I ⥤ ℕᵒᵖ) :
    ReflectsIdentities deg ↔
      ∀ ⦃a b : I⦄ (f : a ⟶ b), ¬ IdentityArrow f →
        (deg.obj b).unop < (deg.obj a).unop := by
  constructor
  · intro h a b f hf
    have hle : (deg.obj b).unop ≤ (deg.obj a).unop :=
      leOfHom (deg.map f).unop
    apply lt_of_le_of_ne hle
    intro he
    have hobj : deg.obj a = deg.obj b := Opposite.unop_injective he.symm
    exact hf (h f ((degreeIdentity_iff (deg.map f)).2 hobj))
  · intro h a b f hi
    classical
    by_contra hf
    have hlt := h f hf
    have he : (deg.obj a).unop = (deg.obj b).unop :=
      congrArg Opposite.unop ((degreeIdentity_iff (deg.map f)).1 hi)
    exact (ne_of_lt hlt) he.symm

/-- A genuine nonidentity endomorphism rules out every possible inverse
degree functor (not only a particular assigned degree). -/
theorem endomorphism_eq_id (deg : I ⥤ ℕᵒᵖ)
    (hd : ReflectsIdentities deg) {a : I} (f : a ⟶ a) :
    f = 𝟙 a := by
  have hi : IdentityArrow (deg.map f) := (degreeIdentity_iff (deg.map f)).2 rfl
  obtain ⟨h, he⟩ := hd f hi
  exact he.trans (eqToHom_refl a h)

/-- Equivalently one can use existence of an actual degree functor with
the strict degree-drop property, not just a function on vertices. -/
theorem isInverseCategory_iff_strictDrop :
    IsInverseCategory I ↔
      ∃ deg : I ⥤ ℕᵒᵖ, ∀ ⦃a b : I⦄ (f : a ⟶ b), ¬ IdentityArrow f →
        (deg.obj b).unop < (deg.obj a).unop := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, (reflectsIdentities_iff_strictDrop d).1 hd⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, (reflectsIdentities_iff_strictDrop d).2 hd⟩

end Generic

end LeanFormalizations.CategoryTheory.InverseDegree

end
