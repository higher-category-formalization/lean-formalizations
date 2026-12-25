module

public import Mathlib.CategoryTheory.Bicategory.CatEnriched
public import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

/-!
# Strict bicategories as Cat-enriched categories

Riehl–Verity, Elements of ∞-Category Theory, Exercise B.1.i, p. 424.
The stock CatEnriched construction gives the direction from Cat-enrichment
to a strict bicategory. Here the literal reverse construction takes the
original hom-categories, uses the original identity arrows, and uncurries
the original bicategorical precomposition action. The strict unit and
associativity equations give exactly the enriched composition laws.
Both roundtrip comparisons retain the original 1- and 2-cell operations.

Mathlib's CatEnriched construction by Mario Carneiro and Emily Riehl
(copyright (c) 2025 Mario Carneiro), Bicategory.Strict by Yuma Mizuno and
Functor.uncurry are used at revision 56a005855ea17e0b0958f73ec801ae140b0a1679,
Apache-2.0. No separate replacement enrichment or duplicate forward construction.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.StrictCatEnrichment

noncomputable section

variable {K : Type u} [Bicategory.{w,v} K]

/-- Actual horizontal composition on the two hom-categories. -/
def horizontalFunctor (a b c : K) : ((a ⟶ b) × (b ⟶ c)) ⥤ (a ⟶ c) :=
  Functor.uncurry.obj (precomposing a b c)

/-- The actual horizontal composite of 2-cells. -/
def horizontalCell {a b c : K} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') : f ≫ g ⟶ f' ≫ g' :=
  (horizontalFunctor a b c).map (X := (f, g)) (Y := (f', g')) (η, θ)

theorem horizontalCell_eq {a b c : K} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    horizontalCell η θ = η ▷ g ≫ f' ◁ θ := rfl

section Strict

variable [Bicategory.Strict K]

/-- The actual strict left unit law on the map of the composition functor. -/
theorem id_horizontalCell_heq {a b : K} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (horizontalCell (𝟙 (𝟙 a)) η) η := by
  apply (conj_eqToHom_iff_heq _ _ (Bicategory.Strict.id_comp f)
    (Bicategory.Strict.id_comp g)).1
  simp only [horizontalCell_eq, id_whiskerRight, Category.id_comp,
    id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, eqToIso]

/-- The actual strict right unit law. -/
theorem horizontalCell_id_heq {a b : K} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (horizontalCell η (𝟙 (𝟙 b))) η := by
  apply (conj_eqToHom_iff_heq _ _ (Bicategory.Strict.comp_id f)
    (Bicategory.Strict.comp_id g)).1
  simp only [horizontalCell_eq, whiskerLeft_id, Category.comp_id,
    whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso, eqToIso]

/-- Horizontal composition is associative with the strict object equalities. -/
theorem horizontalCell_assoc_heq {a b c d : K} {f f' : a ⟶ b}
    {g g' : b ⟶ c} {h h' : c ⟶ d}
    (η : f ⟶ f') (θ : g ⟶ g') (κ : h ⟶ h') :
    HEq (horizontalCell (horizontalCell η θ) κ) (horizontalCell η (horizontalCell θ κ)) := by
  apply (conj_eqToHom_iff_heq _ _ (Bicategory.Strict.assoc f g h)
    (Bicategory.Strict.assoc f' g' h')).1
  change horizontalCell (horizontalCell η θ) κ =
    (eqToIso (Bicategory.Strict.assoc f g h)).hom ≫
      horizontalCell η (horizontalCell θ κ) ≫
        (eqToIso (Bicategory.Strict.assoc f' g' h')).inv
  rw [← Bicategory.Strict.associator_eqToIso f g h,
    ← Bicategory.Strict.associator_eqToIso f' g' h']
  simp only [horizontalCell_eq]
  bicategory

end Strict

/-- A separate type synonym behind the reverse enrichment construction.
This avoids adding a competing global enrichment instance to the original K. -/
def AsCatEnriched (K : Type u) := K

namespace AsCatEnriched

variable [Bicategory.Strict K]

/-- The original hom-categories with the original composition bifunctor
and identities satisfy the Cat-enriched category axioms. -/
instance strictEnrichedCategory : EnrichedCategory Cat.{w,v} (AsCatEnriched K) where
  Hom a b := Cat.of ((show K from a) ⟶ (show K from b))
  id a := ((Functor.const Cat.chosenTerminal.{w,v}).obj (𝟙 (show K from a))).toCatHom
  comp a b c := (horizontalFunctor (show K from a) (show K from b)
    (show K from c)).toCatHom
  id_comp a b := by
    apply Cat.Hom.ext
    apply Functor.hext
    · intro f
      exact Bicategory.Strict.id_comp f
    · intro f g η
      simp only [CategoryTheory.Monoidal.leftUnitor_inv, CategoryTheory.Monoidal.whiskerRight,
        Functor.toCatHom_toFunctor, Cat.Hom.id_toFunctor]
      change HEq (horizontalCell (𝟙 (𝟙 (show K from a))) η) η
      exact id_horizontalCell_heq η
  comp_id a b := by
    apply Cat.Hom.ext
    apply Functor.hext
    · intro f
      exact Bicategory.Strict.comp_id f
    · intro f g η
      simp only [CategoryTheory.Monoidal.rightUnitor_inv, CategoryTheory.Monoidal.whiskerLeft,
        Functor.toCatHom_toFunctor, Cat.Hom.id_toFunctor]
      change HEq (horizontalCell η (𝟙 (𝟙 (show K from b)))) η
      exact horizontalCell_id_heq η
  assoc a b c d := by
    apply Cat.Hom.ext
    apply Functor.hext
    · intro p
      exact Bicategory.Strict.assoc p.1 p.2.1 p.2.2
    · intro p q η
      simp only [CategoryTheory.Monoidal.associator_inv]
      change HEq (horizontalCell (horizontalCell η.1 η.2.1) η.2.2)
        (horizontalCell η.1 (horizontalCell η.2.1 η.2.2))
      exact horizontalCell_assoc_heq η.1 η.2.1 η.2.2

/-- Literal comparison to the forward stock construction: object. -/
abbrev roundTripObj (a : K) : CatEnriched (AsCatEnriched K) := a

/-- Literal comparison to the forward stock construction: 1-cell. -/
abbrev roundTripHom {a b : K} (f : a ⟶ b) :
    roundTripObj a ⟶ roundTripObj b := f

/-- Literal comparison to the forward stock construction: 2-cell. -/
abbrev roundTripCell {a b : K} {f g : a ⟶ b} (η : f ⟶ g) :
    roundTripHom f ⟶ roundTripHom g := η

theorem roundTrip_id (a : K) :
    𝟙 (roundTripObj a) = roundTripHom (𝟙 a) := rfl

theorem roundTrip_comp {a b c : K} (f : a ⟶ b) (g : b ⟶ c) :
    roundTripHom f ≫ roundTripHom g = roundTripHom (f ≫ g) := rfl

theorem roundTrip_cell_id {a b : K} (f : a ⟶ b) :
    𝟙 (roundTripHom f) = roundTripCell (𝟙 f) := rfl

theorem roundTrip_cell_comp {a b : K} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) :
    roundTripCell η ≫ roundTripCell θ = roundTripCell (η ≫ θ) := rfl

theorem roundTrip_whiskerLeft {a b c : K} (f : a ⟶ b) {g h : b ⟶ c}
    (η : g ⟶ h) :
    HEq (@Bicategory.whiskerLeft (CatEnriched (AsCatEnriched K))
      (CatEnriched.instBicategory (C := AsCatEnriched K))
      (roundTripObj a) (roundTripObj b) (roundTripObj c)
      (roundTripHom f) (roundTripHom g) (roundTripHom h) (roundTripCell η))
      (roundTripCell (f ◁ η)) := by
  change HEq (horizontalCell (K := K) (𝟙 f) η) (f ◁ η)
  simp only [horizontalCell_eq, id_whiskerRight, Category.id_comp, heq_eq_eq]

theorem roundTrip_whiskerRight {a b c : K} {f g : a ⟶ b}
    (η : f ⟶ g) (h : b ⟶ c) :
    HEq (@Bicategory.whiskerRight (CatEnriched (AsCatEnriched K))
      (CatEnriched.instBicategory (C := AsCatEnriched K))
      (roundTripObj a) (roundTripObj b) (roundTripObj c)
      (roundTripHom f) (roundTripHom g) (roundTripCell η) (roundTripHom h))
      (roundTripCell (η ▷ h)) := by
  change HEq (horizontalCell (K := K) η (𝟙 h)) (η ▷ h)
  simp only [horizontalCell_eq, whiskerLeft_id, Category.comp_id, heq_eq_eq]

end AsCatEnriched

section Enriched

variable {D : Type u} [EnrichedCategory Cat.{w,v} D]

/-- Conversely the horizontal action reconstructed from the stock forward
CatEnriched structure is literally the original enriched bifunctor action. -/
theorem catEnriched_horizontalCell {a b c : CatEnriched D} {f f' : a ⟶ b}
    {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    horizontalCell (K := CatEnriched D) η θ = CatEnriched.hComp (C := D) η θ := by
  rw [horizontalCell_eq]
  change CatEnriched.hComp (C := D) η (𝟙 g) ≫ CatEnriched.hComp (C := D) (𝟙 f') θ =
    CatEnriched.hComp (C := D) η θ
  rw [CatEnriched.hComp_comp]
  simp

/-- The reconstructed composition functor equals the supplied enriched one. -/
theorem catEnriched_comp (a b c : CatEnriched D) :
    (horizontalFunctor (K := CatEnriched D) a b c).toCatHom = eComp Cat a b c := by
  apply Cat.Hom.ext
  apply Functor.hext
  · intro p
    rfl
  · intro p q η
    apply heq_of_eq
    change horizontalCell (K := CatEnriched D) η.1 η.2 =
      CatEnriched.hComp (C := D) η.1 η.2
    exact catEnriched_horizontalCell η.1 η.2

/-- The reconstructed identity functor equals the supplied enriched one:
functors from the chosen terminal category are exactly constant functors. -/
theorem catEnriched_id (a : CatEnriched D) :
    ((Functor.const Cat.chosenTerminal.{w,v}).obj (𝟙 a)).toCatHom = eId Cat a := by
  apply Cat.Hom.ext
  exact Cat.fromChosenTerminalEquiv.left_inv (eId Cat a).toFunctor

end Enriched

end

end LeanFormalizations.InfinityCosmos.StrictCatEnrichment

open CategoryTheory Bicategory
open LeanFormalizations.InfinityCosmos.StrictCatEnrichment
open LeanFormalizations.InfinityCosmos.StrictCatEnrichment.AsCatEnriched

universe u' v' w'

noncomputable section

section
variable {K : Type u'} [Bicategory.{w',v'} K] [Bicategory.Strict K]
    {a b c : K} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g')

example : EnrichedCategory Cat.{w',v'} (AsCatEnriched K) := inferInstance

example : horizontalCell η θ = η ▷ g ≫ f' ◁ θ := horizontalCell_eq η θ

example : roundTripHom f ≫ roundTripHom g = roundTripHom (f ≫ g) :=
  roundTrip_comp f g

example : HEq (@Bicategory.whiskerLeft (CatEnriched (AsCatEnriched K))
      (CatEnriched.instBicategory (C := AsCatEnriched K))
      (roundTripObj a) (roundTripObj b) (roundTripObj c)
      (roundTripHom f) (roundTripHom g) (roundTripHom g') (roundTripCell θ))
    (roundTripCell (f ◁ θ)) :=
  roundTrip_whiskerLeft f θ

example : HEq (@Bicategory.whiskerRight (CatEnriched (AsCatEnriched K))
      (CatEnriched.instBicategory (C := AsCatEnriched K))
      (roundTripObj a) (roundTripObj b) (roundTripObj c)
      (roundTripHom f) (roundTripHom f') (roundTripCell η) (roundTripHom g))
    (roundTripCell (η ▷ g)) :=
  roundTrip_whiskerRight η g

end

section
variable {D : Type u'} [EnrichedCategory Cat.{w',v'} D] (a b c : CatEnriched D)

example : (horizontalFunctor a b c).toCatHom = eComp Cat a b c :=
  catEnriched_comp a b c

example : ((Functor.const Cat.chosenTerminal.{w',v'}).obj (𝟙 a)).toCatHom =
    eId Cat a := catEnriched_id a
end

private abbrev P := Cat.of (Fin 1)
private abbrev Q := Cat.of (Fin 2)
private abbrev F₀ : Fin 1 ⥤ Fin 2 := (Functor.const (Fin 1)).obj (0 : Fin 2)
private abbrev F₁ : Fin 1 ⥤ Fin 2 := (Functor.const (Fin 1)).obj (1 : Fin 2)
private abbrev G₀ : Fin 2 ⥤ Fin 2 := (Functor.const (Fin 2)).obj (0 : Fin 2)
private abbrev G₁ : Fin 2 ⥤ Fin 2 := 𝟭 (Fin 2)
private abbrev f₀ : P ⟶ Q := F₀.toCatHom
private abbrev f₁ : P ⟶ Q := F₁.toCatHom
private abbrev g₀ : Q ⟶ Q := G₀.toCatHom
private abbrev g₁ : Q ⟶ Q := G₁.toCatHom

private def ηNat : F₀ ⟶ F₁ where
  app _ := homOfLE (show (0 : Fin 2) ≤ 1 by decide)
  naturality := by
    intro x y m
    exact @Subsingleton.elim ((0 : Fin 2) ⟶ (1 : Fin 2)) inferInstance _ _

private def θNat : G₀ ⟶ G₁ where
  app x := homOfLE (Fin.zero_le x)
  naturality := by
    intro x y m
    exact @Subsingleton.elim ((0 : Fin 2) ⟶ y) inferInstance _ _

private abbrev η₀ : f₀ ⟶ f₁ := ηNat.toCatHom₂
private abbrev θ₀ : g₀ ⟶ g₁ := θNat.toCatHom₂

-- Actual enriched composition operates on both of the original cells.
example :
    (eComp Cat.{0,0} (show AsCatEnriched (Cat.{0,0}) from P)
      (show AsCatEnriched (Cat.{0,0}) from Q)
      (show AsCatEnriched (Cat.{0,0}) from Q)).toFunctor.map
      (X := (f₀, g₀)) (Y := (f₁, g₁)) (η₀, θ₀) =
    horizontalCell η₀ θ₀ := rfl

example : (horizontalCell η₀ θ₀).toNatTrans.app (0 : Fin 1) =
    homOfLE (show (0 : Fin 2) ≤ 1 by decide) :=
  @Subsingleton.elim ((0 : Fin 2) ⟶ (1 : Fin 2)) inferInstance _ _

-- The reconstructed horizontal 2-cell is noninvertible, not an
-- independently chosen identity. Its inverse would be 1→0.
example : ¬ IsIso (roundTripCell (K := Cat.{0,0}) (horizontalCell η₀ θ₀)) := by
  intro h
  obtain ⟨β, _, _⟩ := h.out
  change f₁ ≫ g₁ ⟶ f₀ ≫ g₀ at β
  have bad : (1 : Fin 2) ⟶ (0 : Fin 2) := β.toNatTrans.app (0 : Fin 1)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom bad)
