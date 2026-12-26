module

import LeanFormalizations.CategoryTheory.InternalCurryingTriangle
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
Ordinary-import regressions for RV A.1.7. The actual apex maps,
all-variable naturalities, lower edge, arbitrary moving probe and
the two nonsymmetric Boolean orders are preserved.
-/

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open LeanFormalizations.CategoryTheory.InternalCurryingTriangle
open scoped CategoryTheory.MonoidalCategory

universe u v

namespace InternalCurryingTriangleTests

noncomputable section

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [MonoidalClosed V]

attribute [local instance] canonicalBraid

/-- The exported isomorphisms expose the same chosen actual apex maps. -/
example (a b c : V) : (rightIso a b c).hom = ihomCurry a b c := rfl

example (a b c : V) : (leftIso a b c).hom =
    (pre (β_ b a).hom).app c ≫ ihomCurry b a c := rfl

example (a b c : V) :
    (leftIso a b c).hom ≫ (crossIso a b c).hom = (rightIso a b c).hom :=
  triangle a b c

example (a b c : V) :
    uncurry (uncurry (rightIso a b c).hom) = (α_ a b ((ihom (a ⊗ b)).obj c)).inv ≫
      (ihom.ev (a ⊗ b)).app c :=
  right_double_uncurry a b c

example (a b c : V) :
    uncurry (uncurry (leftIso a b c).hom) = (α_ b a ((ihom (a ⊗ b)).obj c)).inv ≫
      (β_ b a).hom ▷ ((ihom (a ⊗ b)).obj c) ≫ (ihom.ev (a ⊗ b)).app c :=
  left_double_uncurry a b c

/-- All three parameter directions for each original apex and the bottom edge. -/
example {a a' : V} (f : a' ⟶ a) (b c : V) :
    (pre (f ▷ b)).app c ≫ (rightIso a' b c).hom =
      (rightIso a b c).hom ≫ (ihom b).map ((pre f).app c) :=
  right_first f b c

example {b b' : V} (g : b' ⟶ b) (a c : V) :
    (pre (a ◁ g)).app c ≫ (rightIso a b' c).hom =
      (rightIso a b c).hom ≫ (pre g).app ((ihom a).obj c) :=
  right_second g a c

example {c c' : V} (k : c ⟶ c') (a b : V) :
    (ihom (a ⊗ b)).map k ≫ (rightIso a b c').hom =
      (rightIso a b c).hom ≫ (ihom b).map ((ihom a).map k) :=
  right_value k a b

example {a a' : V} (f : a' ⟶ a) (b c : V) :
    (pre (f ▷ b)).app c ≫ (leftIso a' b c).hom =
      (leftIso a b c).hom ≫ (pre f).app ((ihom b).obj c) :=
  left_first f b c

example {b b' : V} (g : b' ⟶ b) (a c : V) :
    (pre (a ◁ g)).app c ≫ (leftIso a b' c).hom =
      (leftIso a b c).hom ≫ (ihom a).map ((pre g).app c) :=
  left_second g a c

example {c c' : V} (k : c ⟶ c') (a b : V) :
    (ihom (a ⊗ b)).map k ≫ (leftIso a b c').hom =
      (leftIso a b c).hom ≫ (ihom a).map ((ihom b).map k) :=
  left_value k a b

example {a a' : V} (f : a' ⟶ a) (b c : V) :
    (pre f).app ((ihom b).obj c) ≫ (crossIso a' b c).hom =
      (crossIso a b c).hom ≫ (ihom b).map ((pre f).app c) :=
  cross_first f b c

example {b b' : V} (g : b' ⟶ b) (a c : V) :
    (ihom a).map ((pre g).app c) ≫ (crossIso a b' c).hom =
      (crossIso a b c).hom ≫ (pre g).app ((ihom a).obj c) :=
  cross_second g a c

example {c c' : V} (k : c ⟶ c') (a b : V) :
    (ihom a).map ((ihom b).map k) ≫ (crossIso a b c').hom =
      (crossIso a b c).hom ≫ (ihom b).map ((ihom a).map k) :=
  cross_value k a b

/-- Any actual moving probe gives the corresponding representing operations. -/
example {w a b c : V} (p : w ⟶ (ihom (a ⊗ b)).obj c) :
    uncurry (uncurry (p ≫ (rightIso a b c).hom)) = (α_ a b w).inv ≫ uncurry p :=
  right_probe p

example {w a b c : V} (p : w ⟶ (ihom (a ⊗ b)).obj c) :
    uncurry (uncurry (p ≫ (leftIso a b c).hom)) =
      (α_ b a w).inv ≫ (β_ b a).hom ▷ w ≫ uncurry p :=
  left_probe p

end

section TypeTests

/-- Distinct binary labels in a genuinely non-symmetric three-variable function. -/
private noncomputable def probe : (((Bool : Type) ⊗ (Bool : Type)) ⊗ (Bool : Type)) ⟶ Bool :=
  TypeCat.ofHom (fun x : (Bool × Bool) × Bool => if x.2 then !(x.1.1 && !x.1.2) else x.1.1 && !x.1.2)

example :
    uncurry (uncurry (curry probe ≫ (rightIso (Bool : Type) Bool Bool).hom))
      (true, (false, false)) = true ∧
    uncurry (uncurry (curry probe ≫ (rightIso (Bool : Type) Bool Bool).hom))
      (false, (true, false)) = false := by
  rw [right_probe, uncurry_curry]
  constructor
  · rfl
  · rfl

example :
    uncurry (uncurry (curry probe ≫ (leftIso (Bool : Type) Bool Bool).hom))
      (false, (true, false)) = true ∧
    uncurry (uncurry (curry probe ≫ (leftIso (Bool : Type) Bool Bool).hom))
      (true, (false, false)) = false := by
  rw [left_probe, uncurry_curry]
  constructor
  · rfl
  · rfl

end TypeTests

end InternalCurryingTriangleTests
