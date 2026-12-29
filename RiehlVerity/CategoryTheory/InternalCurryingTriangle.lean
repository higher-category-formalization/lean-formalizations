module

public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# The natural internal currying triangle in a cartesian closed category

Riehl–Verity, *Elements of ∞-Category Theory*, Lemma A.1.7, printed p. 394.
Both orders use the actual chosen cartesian closed structure. The right
arrow is the existing internal currying isomorphism; the left uses actual
precomposition with the canonical product symmetry. All three parameters
are natural, and the original triangle and probe-level evaluation equations
hold.

The pinned Mathlib internal currying isomorphism and its evaluations
are reused from `Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying`
(Daniel Carranza, 2026, Apache-2.0).
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped CategoryTheory.MonoidalCategory

universe u v

namespace LeanFormalizations.CategoryTheory.InternalCurryingTriangle

noncomputable section

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [MonoidalClosed V]

/-- The canonical symmetry of the chosen cartesian product, not an extra assumption. -/
@[expose, instance_reducible] def canonicalBraid : BraidedCategory V :=
  BraidedCategory.ofCartesianMonoidalCategory

attribute [local instance] canonicalBraid

/-- The two nested exponents in the author's actual orders. -/
@[expose] def rightIso (a b c : V) : (ihom (a ⊗ b)).obj c ≅ (ihom b).obj ((ihom a).obj c) :=
  ihomCurryIso a b c

@[expose] def leftIso (a b c : V) : (ihom (a ⊗ b)).obj c ≅ (ihom a).obj ((ihom b).obj c) :=
  ((internalHom (C := V)).mapIso (β_ b a).op).app c ≪≫ ihomCurryIso b a c

@[expose] def crossIso (a b c : V) :
    (ihom a).obj ((ihom b).obj c) ≅ (ihom b).obj ((ihom a).obj c) :=
  (leftIso a b c).symm ≪≫ rightIso a b c

theorem triangle (a b c : V) :
    (leftIso a b c).hom ≫ (crossIso a b c).hom = (rightIso a b c).hom := by
  simp [crossIso]

/-- The stock right lift commutes with the actual doubly-evaluated diagram. -/
theorem right_double_uncurry (a b c : V) :
    uncurry (uncurry (rightIso a b c).hom) = (α_ a b ((ihom (a ⊗ b)).obj c)).inv ≫
      (ihom.ev (a ⊗ b)).app c :=
  uncurry_uncurry_ihomCurry a b c

/-- The left lift evaluates with the symmetry, not the identity permutation. -/
theorem left_double_uncurry (a b c : V) :
    uncurry (uncurry (leftIso a b c).hom) = (α_ b a ((ihom (a ⊗ b)).obj c)).inv ≫
      (β_ b a).hom ▷ ((ihom (a ⊗ b)).obj c) ≫ (ihom.ev (a ⊗ b)).app c := by
  change uncurry (uncurry ((pre (β_ b a).hom).app c ≫ ihomCurry b a c)) = _
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_uncurry_ihomCurry,
    associator_inv_naturality_right_assoc, id_tensor_pre_app_comp_ev]

/-- Naturality of the actual right currying map in the first exponent. -/
theorem right_first {a a' : V} (f : a' ⟶ a) (b c : V) :
    (pre (f ▷ b)).app c ≫ ihomCurry a' b c =
      ihomCurry a b c ≫ (ihom b).map ((pre f).app c) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_uncurry_ihomCurry,
    uncurry_natural_right, uncurry_pre_app, uncurry_uncurry_ihomCurry,
    associator_inv_naturality_right_assoc, id_tensor_pre_app_comp_ev,
    associator_inv_naturality_left_assoc]

/-- Naturality in the second exponent. -/
theorem right_second {b b' : V} (g : b' ⟶ b) (a c : V) :
    (pre (a ◁ g)).app c ≫ ihomCurry a b' c =
      ihomCurry a b c ≫ (pre g).app ((ihom a).obj c) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_uncurry_ihomCurry,
    uncurry_pre_app, uncurry_natural_left, uncurry_uncurry_ihomCurry,
    associator_inv_naturality_right_assoc, id_tensor_pre_app_comp_ev,
    associator_inv_naturality_middle_assoc]

/-- Naturality in the covariant value object. -/
theorem right_value {c c' : V} (k : c ⟶ c') (a b : V) :
    (ihom (a ⊗ b)).map k ≫ ihomCurry a b c' =
      ihomCurry a b c ≫ (ihom b).map ((ihom a).map k) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_uncurry_ihomCurry,
    uncurry_natural_right, uncurry_natural_right, uncurry_uncurry_ihomCurry,
    associator_inv_naturality_right_assoc, ihom.ev_naturality, Category.assoc]

private theorem pre_app_comp {a b d : V} (f : a ⟶ b) (g : b ⟶ d) (c : V) :
    (pre g).app c ≫ (pre f).app c = (pre (f ≫ g)).app c :=
  (NatTrans.congr_app (pre_map f g) c).symm

/-- Naturality of the actual left currying map in the first exponent. -/
theorem left_first {a a' : V} (f : a' ⟶ a) (b c : V) :
    (pre (f ▷ b)).app c ≫ (leftIso a' b c).hom =
      (leftIso a b c).hom ≫ (pre f).app ((ihom b).obj c) := by
  have hp : (pre (f ▷ b)).app c ≫ (pre (β_ b a').hom).app c =
      (pre (β_ b a).hom).app c ≫ (pre (b ◁ f)).app c := by
    rw [pre_app_comp, pre_app_comp, BraidedCategory.braiding_naturality_right]
  change (pre (f ▷ b)).app c ≫ ((pre (β_ b a').hom).app c ≫ ihomCurry b a' c) =
    ((pre (β_ b a).hom).app c ≫ ihomCurry b a c) ≫ (pre f).app ((ihom b).obj c)
  rw [← Category.assoc, hp, Category.assoc, right_second, ← Category.assoc]

/-- Naturality of the actual left currying map in the second exponent. -/
theorem left_second {b b' : V} (g : b' ⟶ b) (a c : V) :
    (pre (a ◁ g)).app c ≫ (leftIso a b' c).hom =
      (leftIso a b c).hom ≫ (ihom a).map ((pre g).app c) := by
  have hp : (pre (a ◁ g)).app c ≫ (pre (β_ b' a).hom).app c =
      (pre (β_ b a).hom).app c ≫ (pre (g ▷ a)).app c := by
    rw [pre_app_comp, pre_app_comp, BraidedCategory.braiding_naturality_left]
  change (pre (a ◁ g)).app c ≫ ((pre (β_ b' a).hom).app c ≫ ihomCurry b' a c) =
    ((pre (β_ b a).hom).app c ≫ ihomCurry b a c) ≫ (ihom a).map ((pre g).app c)
  rw [← Category.assoc, hp, Category.assoc, right_first, ← Category.assoc]

/-- Naturality of the actual left currying map in the value object. -/
theorem left_value {c c' : V} (k : c ⟶ c') (a b : V) :
    (ihom (a ⊗ b)).map k ≫ (leftIso a b c').hom =
      (leftIso a b c).hom ≫ (ihom a).map ((ihom b).map k) := by
  have hp : (ihom (a ⊗ b)).map k ≫ (pre (β_ b a).hom).app c' =
      (pre (β_ b a).hom).app c ≫ (ihom (b ⊗ a)).map k :=
    (pre_comm_ihom_map (β_ b a).hom k).symm
  change (ihom (a ⊗ b)).map k ≫ ((pre (β_ b a).hom).app c' ≫ ihomCurry b a c') =
    ((pre (β_ b a).hom).app c ≫ ihomCurry b a c) ≫ (ihom a).map ((ihom b).map k)
  rw [← Category.assoc, hp, Category.assoc, right_value, ← Category.assoc]

omit [CartesianMonoidalCategory V] [MonoidalClosed V] in
private theorem cross_square {P P' L L' R R' : V} (l : P ≅ L) (r : P ≅ R)
    (l' : P' ≅ L') (r' : P' ≅ R') (p : P ⟶ P') (f : L ⟶ L') (g : R ⟶ R')
    (hl : p ≫ l'.hom = l.hom ≫ f) (hr : p ≫ r'.hom = r.hom ≫ g) :
    f ≫ (l'.symm ≪≫ r').hom = (l.symm ≪≫ r).hom ≫ g := by
  change f ≫ (l'.inv ≫ r'.hom) = (l.inv ≫ r.hom) ≫ g
  apply (cancel_epi l.hom).1
  calc
    _ = (l.hom ≫ f) ≫ l'.inv ≫ r'.hom := (Category.assoc _ _ _).symm
    _ = (p ≫ l'.hom) ≫ l'.inv ≫ r'.hom := by rw [hl]
    _ = p ≫ r'.hom := by simp [Category.assoc]
    _ = r.hom ≫ g := hr
    _ = _ := by simp [Category.assoc]

theorem cross_first {a a' : V} (f : a' ⟶ a) (b c : V) :
    (pre f).app ((ihom b).obj c) ≫ (crossIso a' b c).hom =
      (crossIso a b c).hom ≫ (ihom b).map ((pre f).app c) :=
  cross_square (leftIso a b c) (rightIso a b c) (leftIso a' b c) (rightIso a' b c)
    _ _ _ (left_first f b c) (right_first f b c)

theorem cross_second {b b' : V} (g : b' ⟶ b) (a c : V) :
    (ihom a).map ((pre g).app c) ≫ (crossIso a b' c).hom =
      (crossIso a b c).hom ≫ (pre g).app ((ihom a).obj c) :=
  cross_square (leftIso a b c) (rightIso a b c) (leftIso a b' c) (rightIso a b' c)
    _ _ _ (left_second g a c) (right_second g a c)

theorem cross_value {c c' : V} (k : c ⟶ c') (a b : V) :
    (ihom a).map ((ihom b).map k) ≫ (crossIso a b c').hom =
      (crossIso a b c).hom ≫ (ihom b).map ((ihom a).map k) :=
  cross_square (leftIso a b c) (rightIso a b c) (leftIso a b c') (rightIso a b c')
    _ _ _ (left_value k a b) (right_value k a b)

/-- The actual representing operations, at any moving probe. -/
theorem right_probe {w a b c : V} (p : w ⟶ (ihom (a ⊗ b)).obj c) :
    uncurry (uncurry (p ≫ (rightIso a b c).hom)) = (α_ a b w).inv ≫ uncurry p := by
  rw [uncurry_natural_left, uncurry_natural_left, right_double_uncurry,
    associator_inv_naturality_right_assoc, ← uncurry_eq]

theorem left_probe {w a b c : V} (p : w ⟶ (ihom (a ⊗ b)).obj c) :
    uncurry (uncurry (p ≫ (leftIso a b c).hom)) =
      (α_ b a w).inv ≫ (β_ b a).hom ▷ w ≫ uncurry p := by
  rw [uncurry_natural_left, uncurry_natural_left, left_double_uncurry,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, ← uncurry_eq]

end

end LeanFormalizations.CategoryTheory.InternalCurryingTriangle
