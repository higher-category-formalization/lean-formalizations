module

public import RiehlVerity.InfinityCosmos.AbsoluteLiftingAdjunction
public import RiehlVerity.InfinityCosmos.AbsoluteLiftingRestriction
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Detecting left adjoints representably

[Elements, Proposition B.6.2](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=450).
The mate at an identity gives the change of domain needed to convert each
ordinary adjunction bijection into the absolute left lifting bijection.
We work in a bicategory and identify the input square with the identity
in a strict 2-category.

We use Mathlib's [mate correspondence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Adjunction/Mates.lean#L51-L155),
[bicategorical transposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L88-L112)
and [construction from hom equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Adjunction/Basic.lean#L586-L629).
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.RepresentableAdjointCriterion

open AbsoluteLifting

variable {M : Type u} [Bicategory.{w,v} M] {A B : M} (g : A ⟶ B)
  (L : ∀ X : M, (X ⟶ B) ⥤ (X ⟶ A))
  (a : ∀ X, CategoryTheory.Adjunction (L X) (postcomp X g))

/-- Transpose a component of the mate back across the adjunction at the new probe. -/
theorem mate_app {X Y : M} (k : Y ⟶ X) (h : X ⟶ B) :
    (a Y).homEquiv (k ≫ h) (k ≫ (L X).obj h)
      (((CategoryTheory.mateEquiv (G := precomp B k) (H := precomp A k)
        (a X) (a Y)).symm (associatorNatIsoMiddle k g).inv).app h) =
      k ◁ (a X).unit.app h ≫ (α_ k ((L X).obj h) g).inv :=
  (CategoryTheory.unit_mateEquiv_symm (G := precomp B k) (H := precomp A k)
    (a X) (a Y) (associatorNatIsoMiddle k g).inv h).symm

/-- In a strict 2-category the input to the mate correspondence is the
identity transported along the equality of the two composite functors. -/
theorem identity_square [Strict M] {X Y : M} (k : Y ⟶ X) :
    ∃ e : postcomp X g ⋙ precomp B k = precomp A k ⋙ postcomp Y g,
      (associatorNatIsoMiddle k g).inv = eqToHom e := by
  have h (x : X ⟶ A) : (associatorNatIsoMiddle k g).inv.app x =
      eqToHom (Strict.assoc k x g).symm := by
    change (α_ k x g).inv = _
    rw [Strict.associator_eqToIso]
    rfl
  refine ⟨Functor.ext_of_iso (associatorNatIsoMiddle k g).symm
    (fun x ↦ (Strict.assoc k x g).symm) h, ?_⟩
  ext x
  rw [eqToHom_app]
  exact h x

/-- Only the components at the identity of the codomain are needed for
reconstruction. The resulting unit is exactly the given component. -/
theorem recover (H : ∀ {X : M} (k : X ⟶ B), IsIso
    (((CategoryTheory.mateEquiv (G := precomp B k) (H := precomp A k)
      (a B) (a X)).symm (associatorNatIsoMiddle k g).inv).app (𝟙 B))) :
    ∃ d : Bicategory.Adjunction ((L B).obj (𝟙 B)) g,
      d.unit = (a B).unit.app (𝟙 B) := by
  apply (AbsoluteLiftingAdjunction.unit_iff_isAbsoluteLeftLift _).mpr
  apply (isAbsKan_iff_bijective_leftFactor _).mpr
  intro X k z
  let θ : (L X).obj (k ≫ 𝟙 B) ⟶ k ≫ (L B).obj (𝟙 B) :=
    ((CategoryTheory.mateEquiv (G := precomp B k) (H := precomp A k)
      (a B) (a X)).symm (associatorNatIsoMiddle k g).inv).app (𝟙 B)
  have : IsIso θ := H k
  let e := (Iso.homCongr (asIso θ).symm (Iso.refl z)).trans
    ((a X).homEquiv (k ≫ 𝟙 B) z)
  suffices leftFactor (LeftLift.mk ((L B).obj (𝟙 B)) ((a B).unit.app (𝟙 B))) k z =
      e.toFun from this ▸ e.bijective
  funext β
  change _ = (a X).homEquiv _ _ (θ ≫ β ≫ 𝟙 z)
  rw [Category.comp_id, CategoryTheory.Adjunction.homEquiv_naturality_right]
  rw [show (a X).homEquiv _ _ θ = _ from mate_app g L a k (𝟙 B)]
  rfl

/-- The counit recovered from the given unit satisfies the formula on p. 437:
precomposing by the comparison at the right adjoint gives the ordinary counit,
with its domain adjusted by the unitors. -/
theorem counit_formula (d : Bicategory.Adjunction ((L B).obj (𝟙 B)) g)
    (hd : d.unit = (a B).unit.app (𝟙 B)) :
    ((CategoryTheory.mateEquiv (G := precomp B g) (H := precomp A g)
      (a B) (a A)).symm (associatorNatIsoMiddle g g).inv).app (𝟙 B) ≫ d.counit =
      (L A).map ((ρ_ g).hom ≫ (λ_ g).inv) ≫ (a A).counit.app (𝟙 A) := by
  change _ = ((a A).homEquiv (g ≫ 𝟙 B) (𝟙 A)).symm ((ρ_ g).hom ≫ (λ_ g).inv)
  apply ((a A).homEquiv (g ≫ 𝟙 B) (𝟙 A)).eq_symm_apply.mpr
  erw [CategoryTheory.Adjunction.homEquiv_naturality_right, mate_app,
    ← hd, Category.assoc]
  refine Eq.trans ?_ d.right_triangle
  change g ◁ d.unit ≫ (α_ g _ g).inv ≫ d.counit ▷ g = _
  bicategory

/-- Riehl–Verity B.6.2, with the coherence isomorphism in place of the identity
for general bicategories. The condition concerns every change of probe. -/
theorem exists_leftAdjoint_iff :
    (∃ f : B ⟶ A, Nonempty (Bicategory.Adjunction f g)) ↔
      ∃ (F : ∀ X : M, (X ⟶ B) ⥤ (X ⟶ A))
        (b : ∀ X, CategoryTheory.Adjunction (F X) (postcomp X g)),
        ∀ ⦃X Y : M⦄ (k : Y ⟶ X), IsIso
          ((CategoryTheory.mateEquiv (G := precomp B k) (H := precomp A k)
            (b X) (b Y)).symm (associatorNatIsoMiddle k g).inv) := by
  constructor
  · rintro ⟨f, ⟨d⟩⟩
    let e (X : M) (x : X ⟶ B) (y : X ⟶ A) :
        (x ≫ f ⟶ y) ≃ (x ⟶ (postcomp X g).obj y) := d.homEquiv₂
    have he (X : M) (x : X ⟶ B) (y y' : X ⟶ A) (γ : y ⟶ y') (β : x ≫ f ⟶ y) :
        e X x y' (β ≫ γ) = e X x y β ≫ (postcomp X g).map γ := by
      change d.homEquiv₂ (β ≫ γ) = d.homEquiv₂ β ≫ γ ▷ g
      simp only [Bicategory.Adjunction.homEquiv₂_apply, comp_whiskerRight, Category.assoc]
    let F (X : M) := CategoryTheory.Adjunction.leftAdjointOfEquiv
      (G := postcomp X g) (F_obj := fun x ↦ x ≫ f) (e X) (he X)
    let b (X : M) : CategoryTheory.Adjunction (F X) (postcomp X g) :=
      CategoryTheory.Adjunction.adjunctionOfEquivLeft
        (G := postcomp X g) (F_obj := fun x ↦ x ≫ f) (e X) (he X)
    refine ⟨F, b, ?_⟩
    intro X Y k
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro x
    suffices ((CategoryTheory.mateEquiv (G := precomp B k) (H := precomp A k)
        (b X) (b Y)).symm (associatorNatIsoMiddle k g).inv).app x =
        (α_ k x f).hom by rw [this]; exact Iso.isIso_hom _
    apply ((b Y).homEquiv (k ≫ x) (k ≫ (F X).obj x)).injective
    rw [mate_app, ← CategoryTheory.Adjunction.homEquiv_id]
    simp only [b, CategoryTheory.Adjunction.adjunctionOfEquivLeft,
      CategoryTheory.Adjunction.mkOfHomEquiv_homEquiv, e]
    change k ◁ d.homEquiv₂ (𝟙 (x ≫ f)) ≫ (α_ k (x ≫ f) g).inv =
      d.homEquiv₂ (α_ k x f).hom
    rw [Bicategory.Adjunction.homEquiv₂_apply, Bicategory.Adjunction.homEquiv₂_apply]
    bicategory
  · rintro ⟨F, b, H⟩
    have h {X : M} (k : X ⟶ B) := H k
    obtain ⟨d, _⟩ := recover g F b (fun k ↦ by have := h k; infer_instance)
    exact ⟨_, ⟨d⟩⟩

/-- In particular, in a 2-category one can use literal identity squares. -/
theorem strict_iff [Strict M] :
    (∃ f : B ⟶ A, Nonempty (Bicategory.Adjunction f g)) ↔
      ∃ (F : ∀ X : M, (X ⟶ B) ⥤ (X ⟶ A))
        (b : ∀ X, CategoryTheory.Adjunction (F X) (postcomp X g)),
        ∀ ⦃X Y : M⦄ (k : Y ⟶ X),
          ∃ e : postcomp X g ⋙ precomp B k = precomp A k ⋙ postcomp Y g,
            IsIso ((CategoryTheory.mateEquiv (G := precomp B k) (H := precomp A k)
              (b X) (b Y)).symm (eqToHom e)) := by
  rw [exists_leftAdjoint_iff]
  refine exists_congr fun F ↦ exists_congr fun b ↦ ?_
  refine forall_congr' fun X ↦ forall_congr' fun Y ↦ forall_congr' fun k ↦ ?_
  obtain ⟨e, he⟩ := identity_square g k
  rw [he]
  exact ⟨fun h ↦ ⟨e, h⟩, fun ⟨_, h⟩ ↦ h⟩

end LeanFormalizations.InfinityCosmos.RepresentableAdjointCriterion
