module

public import RiehlVerity.InfinityCosmos.AbsoluteLiftingAdjunction
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Functor.Const
/-!
# Natural transposes for prescribed adjunctions

[Phase III DTT IV §4](https://github.com/higher-category-formalization/directed-type-theory/blob/d63a8dfb6a436b5d542b22ddfd3334722b48b9c6/okf/phase3/08-synthesis/applications.md#4-adjunctions-with-prescribed-faces)
compares both transposes for fixed adjunction data. In a bicategory, the maps act on
2-cells between parameterized arrows; the associators identify the endpoints under
precomposition. The `rightLiftEquiv` statements use the restricted identity as in
Riehl–Verity, *Elements of ∞-Category Theory*, Lemma 2.3.7.

This file checks the 2-cell calculation only. It neither constructs coherent
triangle fillers nor shows compatibility or contractibility for prescribed fillers.

We use Mathlib's
[adjunction transpose](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L88-L112)
by Yuma Mizuno and Joël Riou (Apache-2.0; copyright (c) 2025 Yuma Mizuno).
-/

public section

open CategoryTheory Bicategory
open scoped Bicategory

namespace LeanFormalizations.InfinityCosmos.PrescribedTranspose

open LeanFormalizations.InfinityCosmos.AbsoluteLiftingAdjunction
universe u v w
variable {D : Type u} [Bicategory.{w, v} D]
    {A B X Y : D} {f : B ⟶ A} {r : A ⟶ B}
    (adj : Bicategory.Adjunction f r) (b : Y ⟶ X) {k : X ⟶ B} {h : X ⟶ A}

/-- The unit transpose commutes with changing the parameter by precomposition. -/
theorem homEquiv₂_precompose (t : k ≫ f ⟶ h) :
    adj.homEquiv₂ ((α_ b k f).hom ≫ b ◁ t) =
      (b ◁ adj.homEquiv₂ t) ≫ (α_ b h r).inv := by
  simp only [Adjunction.homEquiv₂_apply]
  bicategory

/-- The counit transpose commutes with changing the parameter by precomposition. -/
theorem homEquiv₂_symm_precompose (s : k ⟶ h ≫ r) :
    adj.homEquiv₂.symm ((b ◁ s) ≫ (α_ b h r).inv) =
      (α_ b k f).hom ≫ (b ◁ adj.homEquiv₂.symm s) := by
  simp only [Adjunction.homEquiv₂_symm_apply]
  bicategory

/-- The unit transpose square with the right unitor retained in the lifting source. -/
theorem rightLiftEquiv_precompose (t : k ≫ f ⟶ h ≫ 𝟙 A) :
    rightLiftEquiv adj (b ≫ k) (b ≫ h)
      ((α_ b k f).hom ≫ (b ◁ t) ≫ (α_ b h (𝟙 A)).inv) =
      (b ◁ rightLiftEquiv adj k h t) ≫ (α_ b h r).inv := by
  simp only [rightLiftEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv,
    Category.id_comp, Adjunction.homEquiv₂_apply]
  bicategory

/-- The inverse square for the same restricted counit and endpoints. -/
theorem rightLiftEquiv_symm_precompose (s : k ⟶ h ≫ r) :
    (rightLiftEquiv adj (b ≫ k) (b ≫ h)).symm ((b ◁ s) ≫ (α_ b h r).inv) =
      (α_ b k f).hom ≫ (b ◁ (rightLiftEquiv adj k h).symm s) ≫ (α_ b h (𝟙 A)).inv := by
  apply (rightLiftEquiv adj (b ≫ k) (b ≫ h)).injective
  rw [Equiv.apply_symm_apply, rightLiftEquiv_precompose, Equiv.apply_symm_apply]

/-- The outgoing identity recovers the specified unit after unitor transport. -/
theorem homEquiv₂_apply_leftUnitor :
    adj.homEquiv₂ ((λ_ f).hom) = adj.unit := by
  simp only [Adjunction.homEquiv₂_apply]
  bicategory

/-- The incoming identity recovers the specified counit after unitor transport. -/
theorem homEquiv₂_symm_apply_leftUnitor_inv :
    adj.homEquiv₂.symm ((λ_ r).inv) = adj.counit := by
  simp only [Adjunction.homEquiv₂_symm_apply]
  bicategory

/-- Only the specified unit enters the forward transpose. -/
theorem homEquiv₂_apply_eq_of_unit_eq (adj' : Bicategory.Adjunction f r)
    (hu : adj.unit = adj'.unit) (t : k ≫ f ⟶ h) :
    adj.homEquiv₂ t = adj'.homEquiv₂ t := by
  simp only [Adjunction.homEquiv₂_apply, hu]

/-- Only the specified counit enters the inverse transpose. -/
theorem homEquiv₂_symm_apply_eq_of_counit_eq (adj' : Bicategory.Adjunction f r)
    (he : adj.counit = adj'.counit) (s : k ⟶ h ≫ r) :
    adj.homEquiv₂.symm s = adj'.homEquiv₂.symm s := by
  simp only [Adjunction.homEquiv₂_symm_apply, he]

/-- All forward transposes agree exactly when the specified units agree. -/
theorem units_eq_iff_transposes_eq (adj' : Bicategory.Adjunction f r) :
    adj.unit = adj'.unit ↔
      ∀ (Z : D) (i : Z ⟶ B) (j : Z ⟶ A) (t : i ≫ f ⟶ j),
        adj.homEquiv₂ t = adj'.homEquiv₂ t := by
  constructor
  · intro hu Z i j t
    exact homEquiv₂_apply_eq_of_unit_eq adj adj' hu t
  · intro p
    rw [← homEquiv₂_apply_leftUnitor adj, ← homEquiv₂_apply_leftUnitor adj']
    exact p B (𝟙 B) f (λ_ f).hom

/-- All inverse transposes agree exactly when the specified counits agree. -/
theorem counits_eq_iff_inverse_transposes_eq (adj' : Bicategory.Adjunction f r) :
    adj.counit = adj'.counit ↔
      ∀ (Z : D) (i : Z ⟶ B) (j : Z ⟶ A) (s : i ⟶ j ≫ r),
        adj.homEquiv₂.symm s = adj'.homEquiv₂.symm s := by
  constructor
  · intro he Z i j s
    exact homEquiv₂_symm_apply_eq_of_counit_eq adj adj' he s
  · intro p
    rw [← homEquiv₂_symm_apply_leftUnitor_inv adj, ← homEquiv₂_symm_apply_leftUnitor_inv adj']
    exact p A r (𝟙 A) (λ_ r).inv

/-- Reconstructing an adjunction from an absolute lift does not replace the supplied counit
in the normalized inverse transpose. -/
theorem rightLiftEquiv_symm_apply_of_absoluteRightLift (ε : r ≫ f ⟶ 𝟙 A)
    (H : RightLift.IsAbsKan (RightLift.mk r ε)) (s : k ⟶ h ≫ r) :
    (rightLiftEquiv (adjunctionOfAbsoluteRightLift ε H) k h).symm s =
      s ▷ f ≫ ((RightLift.mk r ε).whisker h).counit := by
  rw [rightLiftEquiv_symm_apply, adjunctionOfAbsoluteRightLift_counit]

/-- Evaluating the inverse normalized transpose at the incoming identity recovers exactly
the supplied counit followed by the endpoint transport. -/
theorem rightLiftEquiv_symm_identity_of_absoluteRightLift (ε : r ≫ f ⟶ 𝟙 A)
    (H : RightLift.IsAbsKan (RightLift.mk r ε)) :
    (rightLiftEquiv (adjunctionOfAbsoluteRightLift ε H) r (𝟙 A)).symm (λ_ r).inv =
      ε ≫ (ρ_ (𝟙 A)).inv := by
  rw [rightLiftEquiv_symm_apply_of_absoluteRightLift]
  simp only [RightLift.whisker_counit]
  bicategory

namespace Regression

private def T : Cat := Cat.of (Discrete Bool)

private def p : T ⟶ T := ((Functor.const (Discrete Bool)).obj (.mk false)).toCatHom

private theorem p_ne_id : p ≠ 𝟙 T := by
  intro hp
  have e := congrArg (fun (g : T ⟶ T) => (g.toFunctor.obj (.mk true)).as) hp
  change false = true at e
  exact Bool.noConfusion e

local notation "q" => 𝟙 T
local notation "a" => Bicategory.Adjunction.id T
private def t : q ≫ q ⟶ q ≫ 𝟙 T := (λ_ q).hom ≫ (ρ_ q).inv
private def s : q ⟶ q ≫ q := (λ_ q).inv

-- A concrete test of both squares at a provably non-identity precomposition.
example :
    p ≠ 𝟙 T ∧
    (rightLiftEquiv a (p ≫ q) (p ≫ q)
      ((α_ p q q).hom ≫ (p ◁ t) ≫ (α_ p q q).inv) =
      (p ◁ rightLiftEquiv a q q t) ≫ (α_ p q q).inv) ∧
    ((rightLiftEquiv a (p ≫ q) (p ≫ q)).symm ((p ◁ s) ≫ (α_ p q q).inv) =
      (α_ p q q).hom ≫ (p ◁ (rightLiftEquiv a q q).symm s) ≫ (α_ p q q).inv) :=
  ⟨p_ne_id, rightLiftEquiv_precompose a p t, rightLiftEquiv_symm_precompose a p s⟩

end Regression

end LeanFormalizations.InfinityCosmos.PrescribedTranspose
