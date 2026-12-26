/-
Copyright (c) 2026 HCF contributors. All rights reserved.
Released under MIT OR Apache-2.0 as described in the file LICENSE.
-/
module

public import LeanFormalizations.InfinityCosmos.AbsoluteLiftingIso
public import LeanFormalizations.InfinityCosmos.AbsoluteLiftingComposition
public import LeanFormalizations.InfinityCosmos.AbsoluteLiftingAdjunction

/-!
# Absolute right liftings under equivalences of cospans

Riehl–Verity, *Elements of ∞-Category Theory*, Exercise 3.5.ii.
In any bicategory, transport an actual absolute right lifting along the three
chosen object equivalences and the two invertible cospan comparisons. The
construction uses restriction of a lift, the absolute lifting of the identity
from an adjunction, composition, and transport by isomorphisms of all three
sides (Exercise 2.3.vi). No comma-object or extra model assumptions are needed.
-/

public section

open CategoryTheory Bicategory
open LeanFormalizations.InfinityCosmos.AbsoluteLifting
open LeanFormalizations.InfinityCosmos.AbsoluteLiftingAdjunction

universe u v w

namespace LeanFormalizations.InfinityCosmos.AbsoluteLifting

noncomputable section

variable {K : Type u} [Bicategory.{w,v} K]

private def inverseEquivalence {X Y : K} (e : Bicategory.Equivalence X Y) :
    Bicategory.Equivalence Y X :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := e.inv) (g := e.hom)
    e.counit.symm e.unit.symm

/-- Cancel the supplied equivalence on the left of a cospan comparison. -/
private def unbendLeg {X X' Y : K} (e : Bicategory.Equivalence X X')
    {p : X ⟶ Y} {p' : X' ⟶ Y} (i : e.hom ≫ p' ≅ p) :
    p' ≅ e.inv ≫ p :=
  (λ_ p').symm ≪≫ whiskerRightIso e.counit.symm p' ≪≫
    α_ e.inv e.hom p' ≪≫ whiskerLeftIso e.inv i

/-- Reverse a cospan comparison, keeping the actual inverse arrows. -/
private def reverseLeg {A A' B B' : K} (a : Bicategory.Equivalence A A')
    (b : Bicategory.Equivalence B B') {f : B ⟶ A} {f' : B' ⟶ A'}
    (i : b.hom ≫ f' ≅ f ≫ a.hom) : b.inv ≫ f ≅ f' ≫ a.inv :=
  (ρ_ (b.inv ≫ f)).symm ≪≫ whiskerLeftIso (b.inv ≫ f) a.unit ≪≫
    (α_ (b.inv ≫ f) a.hom a.inv).symm ≪≫
    whiskerRightIso (α_ b.inv f a.hom) a.inv ≪≫
    whiskerRightIso (unbendLeg b i).symm a.inv

/-- Restrict the counit of an adjoint equivalence along the specified arrow,
then remove the target right unitor. -/
private def equivLift {A B D : K} (e : Bicategory.Equivalence A B)
    (h : D ⟶ B) : RightLift e.hom h :=
  let t := (RightLift.mk e.inv e.adj.counit).whisker h
  RightLift.mk (h ≫ e.inv)
    (transportRight (Iso.refl (h ≫ e.inv)) (Iso.refl e.hom) (ρ_ h) t.counit)

private def equivLift_isAbsKan {A B D : K} (e : Bicategory.Equivalence A B)
    (h : D ⟶ B) : RightLift.IsAbsKan (equivLift e h) := by
  let t := (RightLift.mk e.inv e.adj.counit).whisker h
  let H : RightLift.IsAbsKan t := restrictRight (isAbsoluteRightKanLift e.adj) h
  apply Classical.choice
  exact (isAbsKan_transportRight_iff (Iso.refl (h ≫ e.inv)) (Iso.refl e.hom)
    (ρ_ h) t.counit).mpr ⟨H⟩

/-- When the target already has the form h ≫ e, use the actual lift h
rather than the isomorphic double composite. -/
private def postEquivComparison {A B D : K} (e : Bicategory.Equivalence A B)
    (h : D ⟶ A) : h ≅ (h ≫ e.hom) ≫ e.inv :=
  (ρ_ h).symm ≪≫ whiskerLeftIso h e.unit ≪≫ (α_ h e.hom e.inv).symm

private def postEquivLift {A B D : K} (e : Bicategory.Equivalence A B)
    (h : D ⟶ A) : RightLift e.hom (h ≫ e.hom) :=
  RightLift.mk h
    (transportRight (postEquivComparison e h) (Iso.refl e.hom)
      (Iso.refl (h ≫ e.hom)) (equivLift e (h ≫ e.hom)).counit)

private def postEquivLift_isAbsKan {A B D : K} (e : Bicategory.Equivalence A B)
    (h : D ⟶ A) : RightLift.IsAbsKan (postEquivLift e h) := by
  apply Classical.choice
  exact (isAbsKan_transportRight_iff (postEquivComparison e h) (Iso.refl e.hom)
    (Iso.refl (h ≫ e.hom)) (equivLift e (h ≫ e.hom)).counit).mpr
    ⟨equivLift_isAbsKan e (h ≫ e.hom)⟩

section Cospans

variable {A A' B B' C C' : K}
    (a : Bicategory.Equivalence A A') (b : Bicategory.Equivalence B B')
    (c : Bicategory.Equivalence C C')
    {f : B ⟶ A} {g : C ⟶ A} {f' : B' ⟶ A'} {g' : C' ⟶ A'}
    (φ : b.hom ≫ f' ≅ f ≫ a.hom) (ψ : c.hom ≫ g' ≅ g ≫ a.hom)

/-- Transport a specified lifting cell along a pseudocommuting equivalence
of cospans, without yet asserting its absoluteness. -/
def transportCospanRightLift (r : C ⟶ B) (ε : r ≫ f ⟶ g) : RightLift f' g' :=
  let t := (RightLift.mk r ε).whisker c.inv
  let s := postEquivLift a (c.inv ≫ g)
  let st := pasteRight s t
  let u := equivLift (inverseEquivalence b) st.lift
  let p := pasteRight st u
  RightLift.mk p.lift
    (transportRight (Iso.refl p.lift) (unbendLeg b φ)
      (unbendLeg c ψ ≪≫ (α_ c.inv g a.hom).symm).symm p.counit)

/-- Read back the transported diagonal from the two outer equivalences
and the original lift. -/
theorem transportCospanRightLift_lift (r : C ⟶ B) (ε : r ≫ f ⟶ g) :
    (transportCospanRightLift a b c φ ψ r ε).lift = (c.inv ≫ r) ≫ b.hom := (rfl)

/-- Restriction, pasting twice, then changing the two sides by isomorphisms
preserves the absolute lifting property at every parameter object. -/
def isAbsKan_transportCospanRightLift (r : C ⟶ B) (ε : r ≫ f ⟶ g)
    (H : RightLift.IsAbsKan (RightLift.mk r ε)) :
    RightLift.IsAbsKan (transportCospanRightLift a b c φ ψ r ε) := by
  let t := (RightLift.mk r ε).whisker c.inv
  let s := postEquivLift a (c.inv ≫ g)
  let st := pasteRight s t
  let u := equivLift (inverseEquivalence b) st.lift
  let p := pasteRight st u
  let Ht : RightLift.IsAbsKan t := restrictRight H c.inv
  let Hs : RightLift.IsAbsKan s := postEquivLift_isAbsKan a (c.inv ≫ g)
  let Hst : RightLift.IsAbsKan st := by
    apply Classical.choice
    exact (isAbsKan_iff_pasteRight Hs t).mp ⟨Ht⟩
  let Hu : RightLift.IsAbsKan u := equivLift_isAbsKan (inverseEquivalence b) st.lift
  let Hp : RightLift.IsAbsKan p := by
    apply Classical.choice
    exact (isAbsKan_iff_pasteRight Hst u).mp ⟨Hu⟩
  apply Classical.choice
  exact (isAbsKan_transportRight_iff (Iso.refl p.lift) (unbendLeg b φ)
    (unbendLeg c ψ ≪≫ (α_ c.inv g a.hom).symm).symm p.counit).mpr ⟨Hp⟩

include a b c φ ψ in
/-- Elements, Exercise 3.5.ii: existence of an absolute right lifting
is invariant under the given equivalence of cospans. -/
theorem existsAbsoluteRightLift_iff_of_cospanEquivalence :
    (∃ (r : C ⟶ B) (ε : r ≫ f ⟶ g), Nonempty (RightLift.IsAbsKan (RightLift.mk r ε))) ↔
    (∃ (r : C' ⟶ B') (ε : r ≫ f' ⟶ g'), Nonempty (RightLift.IsAbsKan (RightLift.mk r ε))) := by
  constructor
  · rintro ⟨r, ε, ⟨H⟩⟩
    let t := transportCospanRightLift a b c φ ψ r ε
    exact ⟨t.lift, t.counit, ⟨isAbsKan_transportCospanRightLift a b c φ ψ r ε H⟩⟩
  · rintro ⟨r, ε, ⟨H⟩⟩
    let t := transportCospanRightLift (inverseEquivalence a) (inverseEquivalence b)
      (inverseEquivalence c) (reverseLeg a b φ) (reverseLeg a c ψ) r ε
    exact ⟨t.lift, t.counit, ⟨isAbsKan_transportCospanRightLift
      (inverseEquivalence a) (inverseEquivalence b) (inverseEquivalence c)
      (reverseLeg a b φ) (reverseLeg a c ψ) r ε H⟩⟩

end Cospans

end

end LeanFormalizations.InfinityCosmos.AbsoluteLifting
