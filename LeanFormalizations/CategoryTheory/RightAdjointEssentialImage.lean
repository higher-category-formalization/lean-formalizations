module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.EssentialImage

/-!
# The generalized essential image of a right adjoint right inverse

Riehl--Verity, Elements of Infinity-Category Theory, Lemma B.4.3.
The actual normalized unit component at an arbitrary generalized element is
invertible exactly when that element is in the essential image of
postcomposition by the supplied right adjoint. The supplied counit, not a
new adjunction, must be invertible.
-/

@[expose] public section

open CategoryTheory Bicategory

noncomputable section

universe u v w

namespace LeanFormalizations.RightAdjointEssentialImage

section Generic

variable {D : Type u} [Bicategory.{w,v} D]
  {a b z : D} {f : a ⟶ b} {g : b ⟶ a}

/-- The actual component of the representable unit, with explicit unitors and
associators so its target is literally `(y ≫ f) ≫ g`. -/
def unitAt (adj : Bicategory.Adjunction f g) (y : z ⟶ a) :
    y ⟶ (y ≫ f) ≫ g :=
  (ρ_ y).inv ≫ y ◁ adj.unit ≫ (α_ y f g).inv

/-- The right triangle and invertible *supplied* counit imply invertibility
of the unit whiskered by the supplied right adjoint. -/
theorem unitWhiskerRight_isIso (adj : Bicategory.Adjunction f g)
    [IsIso adj.counit] : IsIso (g ◁ adj.unit) := by
  have h : IsIso ((g ◁ adj.unit) ≫
      (bicategoricalIso (g ≫ (f ≫ g)) ((g ≫ f) ≫ g)).hom ≫
      adj.counit ▷ g) := by
    change IsIso (rightZigzag adj.unit adj.counit)
    rw [adj.right_triangle]
    infer_instance
  exact (isIso_comp_right_iff _ _).mp h

/-- The unit is invertible on every actual value of postcomposition by g. -/
theorem unitWhiskerImage_isIso (adj : Bicategory.Adjunction f g)
    [IsIso adj.counit] (x : z ⟶ b) : IsIso ((x ≫ g) ◁ adj.unit) := by
  let _ : IsIso (g ◁ adj.unit) := unitWhiskerRight_isIso adj
  have h : IsIso (((x ≫ g) ◁ adj.unit) ≫ (α_ x g (f ≫ g)).hom) := by
    rw [associator_naturality_right]
    infer_instance
  exact (isIso_comp_right_iff _ _).mp h

/-- Whiskering exchange transports invertibility along the actual supplied
isomorphism from a generalized element to a value of g. -/
theorem unitWhiskerIsoTransport (adj : Bicategory.Adjunction f g)
    [IsIso adj.counit] (x : z ⟶ b) (y : z ⟶ a) (e : y ≅ x ≫ g) :
    IsIso (y ◁ adj.unit) := by
  let _ : IsIso ((x ≫ g) ◁ adj.unit) := unitWhiskerImage_isIso adj x
  have h : IsIso ((y ◁ adj.unit) ≫ e.hom ▷ (f ≫ g)) := by
    rw [whisker_exchange]
    infer_instance
  exact (isIso_comp_right_iff _ _).mp h

/-- Lemma B.4.3. All test objects and arrows are arbitrary. The essential
image is Mathlib's actual essential image of the actual postcomposition
functor on the hom-categories. -/
theorem essImage_iff_isIso_unitAt (adj : Bicategory.Adjunction f g)
    [IsIso adj.counit] (y : z ⟶ a) :
    (Bicategory.postcomp z g).essImage y ↔ IsIso (unitAt adj y) := by
  change (∃ x : z ⟶ b, Nonempty (x ≫ g ≅ y)) ↔ IsIso (unitAt adj y)
  constructor
  · rintro ⟨x, ⟨e⟩⟩
    let _ : IsIso (y ◁ adj.unit) := unitWhiskerIsoTransport adj x y e.symm
    unfold unitAt
    infer_instance
  · intro h
    let _ : IsIso (unitAt adj y) := h
    exact ⟨y ≫ f, ⟨(asIso (unitAt adj y)).symm⟩⟩

/-- The boundary readback of the unit is exactly the original whiskering,
not merely some unspecified isomorphism. -/
theorem unitAt_readback (adj : Bicategory.Adjunction f g) (y : z ⟶ a) :
    (ρ_ y).hom ≫ unitAt adj y ≫ (α_ y f g).hom = y ◁ adj.unit := by
  simp [unitAt]

end Generic

end LeanFormalizations.RightAdjointEssentialImage

end

end
