module

public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# The two actual currying paths in a cartesian closed category

RV A.1.2: transport the chosen left-tensor adjunction along the canonical
cartesian symmetry. Both parametrized adjunctions and their triangle use
the actual tensor and internal hom; no additional choice of adjoints.
-/

@[expose] public section

open CategoryTheory Opposite MonoidalCategory BraidedCategory MonoidalClosed

universe u v

noncomputable section

namespace LeanFormalizations.CartesianClosedCurrying

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [MonoidalClosed V]

local instance canonicalBraiding : BraidedCategory V :=
  BraidedCategory.ofCartesianMonoidalCategory

/-- The actual right-tensor adjunction obtained using the canonical cartesian symmetry. -/
def rightTensorAdj (b : V) : tensorRight b ⊣ ihom b :=
  (ihom.adjunction b).ofNatIsoLeft (tensorLeftIsoTensorRight b)

/-- The left-hand path of the ordinary Hom triangle. -/
def leftPath (a b c : V) : (a ⊗ b ⟶ c) ≃ (a ⟶ (ihom b).obj c) :=
  (rightTensorAdj b).homEquiv a c

/-- The right-hand path is the original chosen left-tensor adjunction. -/
def rightPath (a b c : V) : (a ⊗ b ⟶ c) ≃ (b ⟶ (ihom a).obj c) :=
  (ihom.adjunction a).homEquiv b c

theorem leftPath_apply {a b c : V} (h : a ⊗ b ⟶ c) :
    leftPath a b c h = MonoidalClosed.curry ((β_ b a).hom ≫ h) :=
  Adjunction.homEquiv_ofNatIsoLeft_apply (ihom.adjunction b)
    (tensorLeftIsoTensorRight b) h

/-- The other actual parametrized adjunction, with the original parameter b. -/
def flippedParam : (curriedTensor V).flip ⊣₂ (internalHom (C := V)) :=
  ParametrizedAdjunction.mk' rightTensorAdj
    (fun {b b'} f {a c} h => by
      change leftPath a b c (a ◁ f ≫ h) =
        leftPath a b' c h ≫ (pre f).app c
      rw [leftPath_apply, leftPath_apply, ← braiding_naturality_left_assoc f a]
      exact (curry_pre_app f ((β_ b' a).hom ≫ h)).symm)

/-- The bottom path is the composite of the two given currying paths. -/
def across (a b c : V) :
    (a ⟶ (ihom b).obj c) ≃ (b ⟶ (ihom a).obj c) :=
  (leftPath a b c).symm.trans (rightPath a b c)

/-- The literal ordinary Hom triangle (A.1.3). -/
theorem curryingTriangle (a b c : V) :
    (leftPath a b c).trans (across a b c) = rightPath a b c := by
  ext h
  change rightPath a b c ((leftPath a b c).symm (leftPath a b c h)) =
    rightPath a b c h
  rw [Equiv.symm_apply_apply]

/-- Naturality of the bottom path in the first tensor variable. -/
theorem across_naturality_left {a a' b c : V} (f : a ⟶ a')
    (g : a' ⟶ (ihom b).obj c) :
    across a b c (f ≫ g) = across a' b c g ≫ (pre f).app c := by
  have hL : (leftPath a b c).symm (f ≫ g) =
      f ▷ b ≫ (leftPath a' b c).symm g :=
    (flippedParam (V := V)).homEquiv_symm_naturality_two f g
  have hR : rightPath a b c (f ▷ b ≫ (leftPath a' b c).symm g) =
      rightPath a' b c ((leftPath a' b c).symm g) ≫ (pre f).app c :=
    (internalHomAdjunction₂ (C := V)).homEquiv_naturality_one f
      ((leftPath a' b c).symm g)
  change rightPath a b c ((leftPath a b c).symm (f ≫ g)) =
    rightPath a' b c ((leftPath a' b c).symm g) ≫ (pre f).app c
  rw [hL, hR]

/-- Naturality of the bottom path in the second tensor variable. -/
theorem across_naturality_right {a b b' c : V} (f : b ⟶ b')
    (g : a ⟶ (ihom b').obj c) :
    across a b c (g ≫ (pre f).app c) = f ≫ across a b' c g := by
  have hL : (leftPath a b c).symm (g ≫ (pre f).app c) =
      a ◁ f ≫ (leftPath a b' c).symm g :=
    (flippedParam (V := V)).homEquiv_symm_naturality_one f g
  have hR : rightPath a b c (a ◁ f ≫ (leftPath a b' c).symm g) =
      f ≫ rightPath a b' c ((leftPath a b' c).symm g) :=
    (internalHomAdjunction₂ (C := V)).homEquiv_naturality_two f
      ((leftPath a b' c).symm g)
  change rightPath a b c ((leftPath a b c).symm (g ≫ (pre f).app c)) =
    f ≫ rightPath a b' c ((leftPath a b' c).symm g)
  rw [hL, hR]

/-- Naturality of the bottom path in the codomain. -/
theorem across_naturality_codomain {a b c c' : V} (f : c ⟶ c')
    (g : a ⟶ (ihom b).obj c) :
    across a b c' (g ≫ (ihom b).map f) =
      across a b c g ≫ (ihom a).map f := by
  have hL : (leftPath a b c').symm (g ≫ (ihom b).map f) =
      (leftPath a b c).symm g ≫ f :=
    (flippedParam (V := V)).homEquiv_symm_naturality_three f g
  have hR : rightPath a b c' ((leftPath a b c).symm g ≫ f) =
      rightPath a b c ((leftPath a b c).symm g) ≫ (ihom a).map f :=
    (internalHomAdjunction₂ (C := V)).homEquiv_naturality_three f
      ((leftPath a b c).symm g)
  change rightPath a b c' ((leftPath a b c').symm (g ≫ (ihom b).map f)) =
    rightPath a b c ((leftPath a b c).symm g) ≫ (ihom a).map f
  rw [hL, hR]

end LeanFormalizations.CartesianClosedCurrying
