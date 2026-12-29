module

public import RiehlVerity.InfinityCosmos.AbsoluteLiftingAdjunction
public import RiehlVerity.InfinityCosmos.AbsoluteLiftingRestriction
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Right exact transformations of absolute right liftings

[Elements B.6.3–B.6.5 and Exercise B.6.i](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=451).
The two boundary cells may be arbitrary. For strictly commuting cospans
take transported identities. In the counit case the second square is the
canonical composite of unitors.

We use Mathlib's [right lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L342-L399)
and [absolute liftings](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L244-L331)
by Yuma Mizuno (copyright 2023), and
[mates](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L116-L158)
by Yuma Mizuno and Joël Riou (copyright 2025 Yuma Mizuno).
Mathlib is licensed under Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.RightExactLifts

open AbsoluteLifting AbsoluteLiftingAdjunction

noncomputable section

variable {M : Type u} [Bicategory.{w,v} M] {A B C A' B' C' : M}
  {f : B ⟶ A} {g : C ⟶ A} {f' : B' ⟶ A'} {g' : C' ⟶ A'}
  {u : A ⟶ A'} {v : B ⟶ B'} {w : C ⟶ C'}
  (p : v ≫ f' ⟶ f ≫ u) (q : g ≫ u ⟶ w ≫ g')
  (s : RightLift f g) {t : RightLift f' g'} (ht : RightLift.IsAbsKan t)

/-- The left-hand pasting in B.6.4, retaining the two boundary cells. -/
def image : RightLift f' (w ≫ g') :=
  RightLift.mk (s.lift ≫ v)
    ((α_ s.lift v f').hom ≫ s.lift ◁ p ≫ (α_ s.lift f u).inv ≫ s.counit ▷ u ≫ q)

/-- The unique comparison into the restriction of the target lift. -/
def comparison : s.lift ≫ v ⟶ w ≫ t.lift :=
  RightLift.IsAbsKan.desc ht (h := w) (image p q s)

/-- B.6.3. A transformation of absolute right lifting diagrams is right exact
if the induced comparison is invertible. Only the target universal property
is needed to construct the comparison. -/
def IsRightExact {s : RightLift f g} (_hs : RightLift.IsAbsKan s)
    (ht : RightLift.IsAbsKan t) : Prop :=
  IsIso (comparison p q s ht)

/-- The pasting identity that characterizes B.6.4. -/
theorem comparison_eq_iff (τ : s.lift ≫ v ⟶ w ≫ t.lift) :
    comparison p q s ht = τ ↔
      τ ▷ f' ≫ (t.whisker w).counit = (image p q s).counit := by
  have h := RightLift.IsKan.fac (ht w) (image p q s)
  constructor
  · rintro rfl
    exact h
  · intro e
    exact (ht w).hom_ext (h.trans e.symm)

/-- Exactness is precisely preservation of the absolute right lifting by
the left pasting of B.6.4, including stability under every restriction. -/
theorem exact_iff_preserves {s : RightLift f g} (hs : RightLift.IsAbsKan s)
    (ht : RightLift.IsAbsKan t) :
    IsRightExact p q hs ht ↔ Nonempty (RightLift.IsAbsKan (image p q s)) := by
  constructor
  · intro H
    have : IsIso (comparison p q s ht) := H
    let e := asIso (comparison p q s ht)
    let i : image p q s ≅ t.whisker w :=
      CostructuredArrow.isoMk e
        ((comparison_eq_iff p q s ht _).mp rfl)
    exact ⟨RightLift.IsAbsKan.ofIsoAbsKan (restrictRight ht w) i.symm⟩
  · rintro ⟨H⟩
    let i := RightLift.IsKan.uniqueUpToIso (RightLift.IsAbsKan.isKan H) (ht w)
    exact Iso.isIso_hom ((CostructuredArrow.proj (postcomp C f') (w ≫ g')).mapIso i)

variable {r : A ⟶ B} {r' : A' ⟶ B'} (d : Bicategory.Adjunction f r)
    (d' : Bicategory.Adjunction f' r')

/-- B.6.i, the comparison of counit triangles is the actual mate. -/
theorem comparison_counit :
    comparison p ((λ_ u).hom ≫ (ρ_ u).inv) (RightLift.mk r d.counit)
      (isAbsoluteRightKanLift d') = Bicategory.mateEquiv d d' p := by
  change d'.homEquiv₂
    (𝟙 _ ≫ ((α_ r v f').hom ≫ r ◁ p ≫ (α_ r f u).inv ≫ d.counit ▷ u ≫
      (λ_ u).hom ≫ (ρ_ u).inv) ≫ (ρ_ u).hom) = _
  rw [Bicategory.Adjunction.homEquiv₂_apply, Bicategory.mateEquiv_apply']
  bicategory

/-- B.6.5 for a general square. The counit diagrams are absolute by the
adjunctions. No exactness hypothesis on the square is required. -/
theorem mate_iff_exact :
    IsIso (Bicategory.mateEquiv d d' p) ↔
      IsRightExact p ((λ_ u).hom ≫ (ρ_ u).inv) (isAbsoluteRightKanLift d)
        (isAbsoluteRightKanLift d') := by
  unfold IsRightExact
  rw [comparison_counit]

/-- For the commuting square of left adjoints in B.6.5 both boundary
cells are transported identities in the strict 2-category. -/
theorem commuting_square [Strict M] (e : v ≫ f' = f ≫ u) :
    IsIso (Bicategory.mateEquiv d d' (eqToHom e)) ↔
      IsRightExact (eqToHom e) (eqToHom ((Strict.id_comp u).trans (Strict.comp_id u).symm))
        (isAbsoluteRightKanLift d) (isAbsoluteRightKanLift d') := by
  have h : (λ_ u).hom ≫ (ρ_ u).inv =
      eqToHom ((Strict.id_comp u).trans (Strict.comp_id u).symm) := by
    rw [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
    simp
  rw [← h]
  exact mate_iff_exact (eqToHom e) d d'

end

end LeanFormalizations.InfinityCosmos.RightExactLifts
