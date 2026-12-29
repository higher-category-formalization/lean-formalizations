module

import RiehlVerity.InfinityCosmos.TwoMates

/-!
A square in Cat with constant bottom and constant top as its parallel
composites. The original transformation is noninvertible, while both
its mates are invertible. The four adjunctions use the initial and final
objects of the walking arrow.
-/

open CategoryTheory Bicategory

namespace LeanFormalizations.TwoMatesTests

open InfinityCosmos.TwoMates

noncomputable section

private abbrev P := Cat.of PUnit.{1}
private abbrev I := Cat.of (Fin 2)
private def p : I ⟶ P := ((Functor.const _).obj PUnit.unit).toCatHom
private def e (i : Fin 2) : P ⟶ I := ((Functor.const _).obj i).toCatHom
private theorem thin (x y : Fin 2) (a b : x ⟶ y) : a = b := Subsingleton.elim _ _
private def up (x : Fin 2) : x ⟶ (1 : Fin 2) := homOfLE (Fin.le_last x)
private def start (x : Fin 2) : (0 : Fin 2) ⟶ x := homOfLE (Fin.zero_le x)

private def terminal : Bicategory.Adjunction p (e 1) where
  unit := ⟨{ app := fun x ↦ up x
             naturality := by intro x y h; exact thin x 1 _ _ }⟩
  counit := 𝟙 _
  left_triangle := by apply Cat.Hom₂.ext; ext x; rfl
  right_triangle := by apply Cat.Hom₂.ext; ext x; exact thin 1 1 _ _

private def initial : Bicategory.Adjunction (e 0) p where
  unit := 𝟙 _
  counit := ⟨{ app := fun x ↦ start x
               naturality := by intro x y h; exact thin 0 y _ _ }⟩
  left_triangle := by apply Cat.Hom₂.ext; ext x; exact thin 0 0 _ _
  right_triangle := by apply Cat.Hom₂.ext; ext x; rfl

private def square : p ≫ e 0 ⟶ p ≫ e 1 :=
  ⟨{ app := fun _ ↦ up 0
     naturality := by intro x y h; exact thin 0 1 _ _ }⟩

theorem notIso : ¬ IsIso square := by
  intro h
  have back : (1 : Fin 2) ⟶ (0 : Fin 2) := (inv square).toNatTrans.app (0 : Fin 2)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom back)

theorem both :
    IsIso (Bicategory.mateEquiv terminal initial square) ∧
      IsIso ((Bicategory.mateEquiv initial terminal).symm square) := by
  have h : (Bicategory.mateEquiv initial terminal).symm square = 𝟙 (𝟙 P) := by
    apply Cat.Hom₂.ext
    ext x
    rfl
  have hx : IsIso ((Bicategory.mateEquiv initial terminal).symm square) := by
    rw [h]
    exact (Iso.refl (𝟙 P)).isIso_hom
  exact ⟨(isIso_iff terminal initial initial terminal square).mpr hx, hx⟩

theorem inverse :
    letI := both.1
    letI := both.2
    Bicategory.conjugateEquiv (initial.comp terminal) (initial.comp terminal)
      (inv ((Bicategory.mateEquiv initial terminal).symm square)) =
        inv (Bicategory.mateEquiv terminal initial square) := by
  let := both.1
  let := both.2
  exact congrArg Iso.inv (conjugate_iso terminal initial initial terminal square both.2)

open InfinityCosmos HomotopyTwoCategory

universe u v

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {X Y Z B B' A' : D}
    (K : InfinityCosmos D) (s : X ⟶ Z) (t : Y ⟶ Z)
variable {f : of B ⟶ of (comma K s t)} {g : of (comma K s t) ⟶ of B}
    {f' : of B' ⟶ of A'} {g' : of A' ⟶ of B'}
    {l : of B' ⟶ of B} {r : of B ⟶ of B'}
    {l' : of A' ⟶ of (comma K s t)} {r' : of (comma K s t) ⟶ of A'}
    (a : Bicategory.Adjunction f g) (b : Bicategory.Adjunction f' g')
    (c : Bicategory.Adjunction l r) (d : Bicategory.Adjunction l' r') (α : r ≫ f' ⟶ f ≫ r')

theorem fromLegs
    (h₀ : IsIso ((Bicategory.mateEquiv c d).symm α ▷ ofHom (commaP0 K s t)))
    (h₁ : IsIso ((Bicategory.mateEquiv c d).symm α ▷ ofHom (commaP1 K s t))) :
    ∃ e : g ≫ r ≅ r' ≫ g', e.hom = Bicategory.mateEquiv a b α := by
  have h := (comma_iff K s t a b c d α).mpr ⟨h₀, h₁⟩
  exact ⟨asIso _, rfl⟩

end

end LeanFormalizations.TwoMatesTests
