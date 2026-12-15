module

public import LeanFormalizations.InfinityCosmos.CommaConstruction
public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryEquivalence

/-!
# The cone of a competitor along a supplied right Kan counit

[Phase III DTT IV §5](https://github.com/higher-category-formalization/directed-type-theory/blob/d63a8dfb6a436b5d542b22ddfd3334722b48b9c6/okf/phase3/08-synthesis/applications.md#5-local-limits-and-the-designated-right-extension)
compares, at a probe `b : X ⟶ B` and an apex `h : X ⟶ C`, competitors
`z : h ⟶ R b` with cones on `F p` over the pulled comma `J_b`, by
`z ↦ (ε p) (R α) (z q)`. Here `q, p` are the comma projections and `α : b q ⟶ u p` is the
outgoing comma edge.

This file constructs that action from comma-shaped data in an arbitrary bicategory,
for a supplied `R : B ⟶ C` and `ε : u ≫ R ⟶ F`, and proves the following:

* `cone_comp`: naturality in the competitor, which is precomposition by a 2-cell;
* `whiskerLeft_cone`: compatibility with precomposition by a probe 1-cell `a : Y ⟶ J`,
  which pulls the comma data back along `a`;
* `whiskerLeft_cone_of_insertion`: at an identity insertion `j : A ⟶ J`, with
  `j ≫ q ≅ u`, `j ≫ p ≅ 𝟙 A` and `j ◁ α` the unit cell, the restricted action is `(u ◁ z) ≫ ε`
  up to the given identifications.

`commaCone` specializes the action to the native comma `commaP0`/`commaP1`/`commaCell` in the
homotopy 2-category of an ∞-cosmos.

This is the calculation only. Universality of `ε`, existence of a coherent
family of counits and equivalences of mapping spaces are not claimed, and the
counit is an input.
-/

public section

open CategoryTheory Bicategory
open scoped Bicategory

namespace LeanFormalizations.InfinityCosmos.RightKanCounitComparison

universe w v u

section General

variable {D : Type u} [Bicategory.{w, v} D] {X A B C J : D}
    (u : A ⟶ B) (R : B ⟶ C) (F : A ⟶ C) (ε : u ≫ R ⟶ F)
    {b : X ⟶ B} {h : X ⟶ C} (q : J ⟶ X) (p : J ⟶ A) (α : q ≫ b ⟶ p ≫ u)

/-- The cone on `F p` over comma-shaped data `(q, p, α)` induced by a competitor `z : h ⟶ b ≫ R`:
`(ε p) (R α) (z q)`, with the associators written out. -/
def cone (z : h ⟶ b ≫ R) : q ≫ h ⟶ p ≫ F :=
  q ◁ z ≫ (α_ q b R).inv ≫ α ▷ R ≫ (α_ p u R).hom ≫ p ◁ ε

/-- Naturality in the competitor: precomposing a competitor by a 2-cell `g : h' ⟶ h`
precomposes its cone by `q ◁ g`. -/
theorem cone_comp {h' : X ⟶ C} (g : h' ⟶ h) (z : h ⟶ b ≫ R) :
    cone u R F ε q p α (g ≫ z) = q ◁ g ≫ cone u R F ε q p α z := by
  simp only [cone, whiskerLeft_comp, Category.assoc]

/-- The comma data pulled back along a probe 1-cell `a : Y ⟶ J`. -/
def pullEdge {Y : D} (a : Y ⟶ J) : (a ≫ q) ≫ b ⟶ (a ≫ p) ≫ u :=
  (α_ a q b).hom ≫ a ◁ α ≫ (α_ a p u).inv

/-- Compatibility with precomposition: whiskering the cone by a probe `a` is the cone of the
same competitor over the pulled comma data. -/
theorem whiskerLeft_cone {Y : D} (a : Y ⟶ J) (z : h ⟶ b ≫ R) :
    a ◁ cone u R F ε q p α z =
      (α_ a q h).inv ≫ cone u R F ε (a ≫ q) (a ≫ p) (pullEdge u q p α a) z ≫ (α_ a p F).hom := by
  simp only [cone, pullEdge, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The action at an identity insertion. Suppose `j : A ⟶ J` satisfies `j ≫ q ≅ u` and
`j ≫ p ≅ 𝟙 A`, and the comma edge restricts along `j` to the unit cell. Then the cone of `z`,
restricted along `j`, is `z` on `u` followed by the supplied counit. -/
theorem whiskerLeft_cone_of_insertion {h : B ⟶ C} (q : J ⟶ B) (p : J ⟶ A) (α : q ≫ 𝟙 B ⟶ p ≫ u)
    (j : A ⟶ J) (eq : j ≫ q ≅ u) (ep : j ≫ p ≅ 𝟙 A)
    (hα : j ◁ α = (α_ j q (𝟙 B)).inv ≫ eq.hom ▷ 𝟙 B ≫ (ρ_ u).hom ≫ (λ_ u).inv ≫
      ep.inv ▷ u ≫ (α_ j p u).hom)
    (z : h ⟶ 𝟙 B ≫ R) :
    j ◁ cone u R F ε q p α z =
      (α_ j q h).inv ≫ eq.hom ▷ h ≫ u ◁ z ≫ u ◁ (λ_ R).hom ≫ ε ≫ (λ_ F).inv ≫
        ep.inv ▷ F ≫ (α_ j p F).hom := by
  have hR : j ◁ α ▷ R = (α_ j (q ≫ 𝟙 B) R).inv ≫ (j ◁ α) ▷ R ≫ (α_ j (p ≫ u) R).hom := by
    bicategory
  have ex : (j ≫ q) ◁ z ≫ eq.hom ▷ (𝟙 B ≫ R) = eq.hom ▷ h ≫ u ◁ z :=
    whisker_exchange eq.hom z
  have ex' : ep.inv ▷ (u ≫ R) ≫ (j ≫ p) ◁ ε = 𝟙 A ◁ ε ≫ ep.inv ▷ F :=
    (whisker_exchange ep.inv ε).symm
  simp only [cone, whiskerLeft_comp, hR, hα, comp_whiskerRight, Category.assoc]
  calc _ = (α_ j q h).inv ≫ ((j ≫ q) ◁ z ≫ eq.hom ▷ (𝟙 B ≫ R)) ≫ u ◁ (λ_ R).hom ≫
        (λ_ (u ≫ R)).inv ≫ (ep.inv ▷ (u ≫ R) ≫ (j ≫ p) ◁ ε) ≫ (α_ j p F).hom := by
        simp only [Category.assoc]
        bicategory
    _ = _ := by
        rw [ex, ex', id_whiskerLeft]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Concrete application: the trivial comma data `(u, 𝟙 A, unit cell)` with the identity
insertion `j = 𝟙 A` satisfies the insertion hypothesis, so the cone of `z` is `(u ◁ z) ≫ ε`
up to unitors. -/
example {h : B ⟶ C} (z : h ⟶ 𝟙 B ≫ R) :
    𝟙 A ◁ cone u R F ε u (𝟙 A) ((ρ_ u).hom ≫ (λ_ u).inv) z =
      (α_ (𝟙 A) u h).inv ≫ (λ_ u).hom ▷ h ≫ u ◁ z ≫ u ◁ (λ_ R).hom ≫ ε ≫ (λ_ F).inv ≫
        (λ_ (𝟙 A)).inv ▷ F ≫ (α_ (𝟙 A) (𝟙 A) F).hom :=
  whiskerLeft_cone_of_insertion u R F ε u (𝟙 A) _ (𝟙 A) (λ_ u) (λ_ (𝟙 A)) (by bicategory) z

end General

section Cosmos

open HomotopyTwoCategory

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] (K : InfinityCosmos D)
    {X A B C : D} (u : A ⟶ B) (b : X ⟶ B)
    (R : of B ⟶ of C) (F : of A ⟶ of C) (ε : ofHom u ≫ R ⟶ F)

/-- The cone of a competitor over the native comma `J_b = b ↓ u` in the homotopy
2-category, using its projections `commaP0`, `commaP1` and the comma cell. -/
noncomputable def commaCone {h : of X ⟶ of C} (z : h ⟶ ofHom b ≫ R) :
    ofHom (commaP0 K b u) ≫ h ⟶ ofHom (commaP1 K b u) ≫ F :=
  cone (ofHom u) R F ε (ofHom (commaP0 K b u)) (ofHom (commaP1 K b u)) (commaCell K b u) z

theorem commaCone_comp {h h' : of X ⟶ of C} (g : h' ⟶ h) (z : h ⟶ ofHom b ≫ R) :
    commaCone K u b R F ε (g ≫ z) = ofHom (commaP0 K b u) ◁ g ≫ commaCone K u b R F ε z :=
  cone_comp _ _ _ _ _ _ _ g z

/-- Compatibility of the native comma cone with precomposition by a probe into the comma. -/
theorem whiskerLeft_commaCone {Y : D} (a : of Y ⟶ of (comma K b u)) {h : of X ⟶ of C}
    (z : h ⟶ ofHom b ≫ R) :
    a ◁ commaCone K u b R F ε z =
      (α_ a _ h).inv ≫
        cone (ofHom u) R F ε (a ≫ ofHom (commaP0 K b u)) (a ≫ ofHom (commaP1 K b u))
          (pullEdge (ofHom u) (ofHom (commaP0 K b u)) (ofHom (commaP1 K b u))
            (commaCell K b u) a) z ≫
        (α_ a _ F).hom :=
  whiskerLeft_cone _ _ _ _ _ _ _ a z

end Cosmos

end LeanFormalizations.InfinityCosmos.RightKanCounitComparison
