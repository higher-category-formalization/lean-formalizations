module

public import LeanFormalizations.CategoryTheory.EilenbergZilberMinimalRigidity
import Mathlib.AlgebraicTopology.ModelCategory.Homotopy
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Weak equivalences between minimal complexes

Proposition 5.1.10 of Cisinski, *Higher Categories and Homotopical Algebra*.
Every weak equivalence between minimal Eilenberg–Zilber presheaves is
an isomorphism. Both composites with a homotopy inverse are rigid by 5.1.9.
-/

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra
open LeanFormalizations.PresheafCylinder

universe u v w
namespace LeanFormalizations.EilenbergZilber

variable {A : Type u} [Category.{v} A] [ModelCategory (Aᵒᵖ ⥤ Type (max w v))]

private theorem presheaf_isCofibrant
    (mono_cof : ∀ {U V : Aᵒᵖ ⥤ Type (max w v)} {f : U ⟶ V}, Mono f → Cofibration f)
    (X : Aᵒᵖ ⥤ Type (max w v)) :
    IsCofibrant X := by
  apply mono_cof
  apply (NatTrans.mono_iff_mono_app (initial.to X)).2
  intro a
  let ev := (evaluation Aᵒᵖ (Type (max w v))).obj a
  have ha : IsInitial ((⊥_ (Aᵒᵖ ⥤ Type (max w v))).obj a) :=
    isColimitOfHasInitialOfPreservesColimit ev
  apply (mono_iff_injective _).2
  intro x
  exact (ha.to (PEmpty : Type (max w v)) x).elim

private def chosenCylinder (I : RelativeCylinderData (Aᵒᵖ ⥤ Type (max w v)))
    (X : Aᵒᵖ ⥤ Type (max w v)) : Cylinder X where
  I := I.cylinder.obj X
  i₀ := I.endpoint₀.app X
  i₁ := I.endpoint₁.app X
  π := I.projection.app X
  i₀_π := I.endpoint₀_projection X
  i₁_π := I.endpoint₁_projection X
  weakEquivalence_π := I.weakEquivalence_projection X

private theorem isIso_of_leftHomotopy_to_id (E : EilenbergZilber A)
    (I : RelativeCylinderData (Aᵒᵖ ⥤ Type (max w v)))
    (mono_cof : ∀ {U V : Aᵒᵖ ⥤ Type (max w v)} {f : U ⟶ V}, Mono f → Cofibration f)
    {X : Aᵒᵖ ⥤ Type (max w v)} [IsCofibrant X] [IsFibrant X]
    (hminimal : ∀ (a : A) (x y : uliftYoneda.{w}.obj a ⟶ X),
      I.BoundaryHomotopic (E.boundary a).uliftFunctorInclusion x y → x = y)
    (f : X ⟶ X) (hf : LeftHomotopyRel f (𝟙 X)) :
    IsIso f := by
  let P := chosenCylinder I X
  let : P.IsGood := ⟨mono_cof (I.mono_boundary X)⟩
  let h := hf.symm.leftHomotopy P
  exact E.isIso_of_homotopy_from_id_of_minimal f I mono_cof hminimal h.h h.h₀ h.h₁

/-- Cisinski 5.1.10. A weak equivalence between two minimal fibrant
Eilenberg–Zilber presheaves is an isomorphism. -/
public theorem isIso_of_weakEquivalence_between_minimal (E : EilenbergZilber A)
    (I : RelativeCylinderData (Aᵒᵖ ⥤ Type (max w v)))
    (mono_cof : ∀ {U V : Aᵒᵖ ⥤ Type (max w v)} {f : U ⟶ V}, Mono f → Cofibration f)
    {X Y : Aᵒᵖ ⥤ Type (max w v)} [IsFibrant X] [IsFibrant Y]
    (hX : ∀ (a : A) (x y : uliftYoneda.{w}.obj a ⟶ X),
      I.BoundaryHomotopic (E.boundary a).uliftFunctorInclusion x y → x = y)
    (hY : ∀ (a : A) (x y : uliftYoneda.{w}.obj a ⟶ Y),
      I.BoundaryHomotopic (E.boundary a).uliftFunctorInclusion x y → x = y)
    (f : X ⟶ Y) [WeakEquivalence f] : IsIso f := by
  let : IsCofibrant X := presheaf_isCofibrant mono_cof X
  let : IsCofibrant Y := presheaf_isCofibrant mono_cof Y
  obtain ⟨g, hgX, hgY⟩ := LeftHomotopyClass.whitehead f
  let : IsIso (f ≫ g) := isIso_of_leftHomotopy_to_id E I mono_cof hX _ hgX
  let : IsIso (g ≫ f) := isIso_of_leftHomotopy_to_id E I mono_cof hY _ hgY
  let : Mono f := mono_of_mono_fac (rfl : f ≫ g = f ≫ g)
  let r := inv (g ≫ f) ≫ g
  have hr : r ≫ f = 𝟙 Y := by
    change (inv (g ≫ f) ≫ g) ≫ f = _
    rw [Category.assoc, IsIso.inv_hom_id]
  refine ⟨⟨r, ?_, hr⟩⟩
  apply (cancel_mono f).mp
  rw [Category.assoc, hr, Category.comp_id, Category.id_comp]

end LeanFormalizations.EilenbergZilber
