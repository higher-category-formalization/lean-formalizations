module

public import RiehlVerity.InfinityCosmos.FiberedConeAdjunction
public import RiehlVerity.InfinityCosmos.CommaCodomainLifting
public import RiehlVerity.InfinityCosmos.AbsoluteLiftingComposition
public import RiehlVerity.InfinityCosmos.AbsoluteLiftingIso

/-!
# Limits of families via ordinary cone restriction

[Elements, Proposition 4.3.4](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=123),
pp. 109–110. Apply 3.6.14 at the diagonal and use the equivalence
over the diagram object from the proof of 4.3.5. Pasting along the
two strict triangles transports absolute lifts and detects invertible
cells. The isofibration property then gives strict representatives.

Mathlib [reversal of equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L276)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno) and
[isomorphism cancellation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L368)
by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright 2017 Kim Morrison). Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Bicategory SimplicialCategory SSet
open scoped Simplicial Bicategory
universe v u
namespace LeanFormalizations.InfinityCosmos.ConeProjectionLifting

open HomotopyTwoCategory AbsoluteLifting DiagramLimits ConeAdjunction

-- The comparison commutes over a fixed base. Paste the lift supplied by
-- its adjoint equivalence, retaining invertibility in both directions.
private theorem across {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {K : InfinityCosmos C} {B D : C} {p q : K.Slice B}
    (e : Bicategory.Equivalence (of p) (of q)) {d : D ⟶ B}
    {i : of D ⟶ of q.left} {ε : i ≫ ofHom q.projection ⟶ ofHom d}
    (H : RightLift.IsAbsKan (RightLift.mk i ε)) :
    ∃ (j : of D ⟶ of p.left) (δ : j ≫ ofHom p.projection ⟶ ofHom d),
      Nonempty (RightLift.IsAbsKan (RightLift.mk j δ)) ∧ (IsIso δ ↔ IsIso ε) := by
  let a : Bicategory.Equivalence (of p.left) (of q.left) :=
    mapEquivalence (forgetSlice K B) (mapEquivalence (Slice.comparisonTwoFunctor K B) e)
  have w : a.hom ≫ ofHom q.projection = ofHom p.projection := Slice.triangle e.hom
  rw [← w]
  have : IsIso a.adj.counit := a.counit.isIso_hom
  have h := (isAbsKan_iff_pasteRight H _).mp ⟨rightOfAdjunction a.adj i⟩
  refine ⟨_, _, h, ?_⟩
  exact (isIso_comp_left_iff (α_ (i ≫ a.inv) a.hom (ofHom q.projection)).inv _).trans
    (isIso_comp_left_iff (((α_ i a.inv a.hom).hom ≫ i ◁ a.adj.counit ≫ (ρ_ i).hom) ▷
      ofHom q.projection) ε)

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    (J : SSet.{v}) (A : C) {D : C} (d : D ⟶ (K.cotensor J A).obj)
local notation "P" => conesOver K J A
local notation "π" => ofHom (Slice.projection (conesOver K J A))

/-- RV 4.3.4 for an arbitrary varying family of diagrams. -/
theorem hasLimit_iff :
    HasLimit K J A (ofHom d) ↔
      ∃ (i : of D ⟶ of (P).left) (ε : i ≫ π ⟶ ofHom d),
        Nonempty (RightLift.IsAbsKan (RightLift.mk i ε)) := by
  obtain ⟨e⟩ := coneSlice K J A
  refine (CommaCodomainLifting.exists_iff K (K.cotensor J A).diagonal d).trans ?_
  constructor
  · rintro ⟨i, ε, ⟨H⟩⟩
    obtain ⟨j, δ, h, _⟩ := across e (d := d) H
    exact ⟨j, δ, h⟩
  · rintro ⟨i, ε, ⟨H⟩⟩
    obtain ⟨j, δ, h, _⟩ := across (Bicategory.Equivalence.mkOfAdjointifyCounit
      e.counit.symm e.unit.symm) (d := d) H
    exact ⟨j, δ, h⟩

/-- Every absolute lifting cell through ordinary cone restriction is invertible. -/
theorem isIso {i : of D ⟶ of (P).left} {ε : i ≫ π ⟶ ofHom d}
    (H : RightLift.IsAbsKan (RightLift.mk i ε)) : IsIso ε := by
  obtain ⟨e⟩ := coneSlice K J A
  obtain ⟨j, δ, ⟨h⟩, w⟩ := across (Bicategory.Equivalence.mkOfAdjointifyCounit
    e.counit.symm e.unit.symm) (d := d) H
  exact w.mp (CommaCodomainLifting.isIso K (K.cotensor J A).diagonal d h.isKan)

/-- Replace the given lift over the *same* family by a strict one. The
isomorphism of lifts recovers the original comparison upon restriction. -/
theorem strictify {i : of D ⟶ of (P).left} {ε : i ≫ π ⟶ ofHom d}
    (H : RightLift.IsAbsKan (RightLift.mk i ε)) :
    ∃ (j : of D ⟶ of (P).left) (w : j ≫ π = ofHom d) (β : i ≅ j),
      β.hom ▷ π ≫ eqToHom w = ε ∧
      Nonempty (RightLift.IsAbsKan (RightLift.mk j (eqToHom w))) := by
  have : IsIso ε := isIso K J A d H
  obtain ⟨j, w, β, hβ⟩ := exists_liftIso_of_isofibration K (P).prop (asIso ε)
  have h : β.hom ▷ π ≫ eqToHom w = ε := congrArg Iso.hom hβ
  refine ⟨j, w, β, h, ?_⟩
  apply (isAbsKan_transportRight_iff β (Iso.refl π) (Iso.refl (ofHom d)) (eqToHom w)).mp
  simpa only [transportRight, Iso.refl_hom, whiskerLeft_id, Category.comp_id, Category.id_comp,
    h] using (show Nonempty (RightLift.IsAbsKan (RightLift.mk i ε)) from ⟨H⟩)

end LeanFormalizations.InfinityCosmos.ConeProjectionLifting
