module

public import LeanFormalizations.CategoryTheory.RankZeroMark
public import LeanFormalizations.CategoryTheory.IntegerHomEnrichment
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Principal lower charts can miss a marked zero arrow

For [HTT A.3.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=912),
the rank order here is *equality*, not the usual linear order on two labels.
Both off-order Hom modules are initial. Nevertheless the enriched walking-arrow
classifier with forward value zero exists. All local mark sets are empty.
The original full-chart inclusions constitute a separating cocone: a descent
from the global attachment to this cocone would identify the two original
objects up to isomorphism. This argument works for every interval comparison
reflecting isomorphisms, not only for strict inversion.
-/

@[expose] public section
open CategoryTheory Limits MonoidalCategory EnrichedCategory
open LeanFormalizations.IntegerHomEnrichment LeanFormalizations.RankZeroMark
open scoped LeanFormalizations.IntegerHomEnrichment

namespace LeanFormalizations.LowerChartZeroMark
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] strictCategory

/-- The discrete two-element *poset*, with its associated category. -/
def Rank := Bool
instance : PartialOrder Rank where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

abbrev rank (x : C) : Rank := x
abbrev original : Small := bundle C
abbrev arrow : Small := bundle A
abbrev groupoid : Small := bundle G
abbrev ψ : arrow ⟶ original := lift (C := A) (D := C) zeroMark
abbrev q : arrow ⟶ groupoid := lift (C := A) (D := G) invert

/-- Off-order Homs genuinely are initial objects in the enriching category. -/
def offOrderInitial (x y : C) (h : ¬rank x ≤ rank y) : IsInitial (hom C x y) := by
  apply IsInitial.ofUniqueHom (fun _ ↦ 0)
  intro M f
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  rw [show z = 0 from off_order h z]; exact map_zero f.hom

/-- The objects of the printed full lower subcategory. -/
abbrev Lower (a : Rank) := {x : C // rank x ≤ a}

/-- Restrict the enrichment, retaining *all* original Hom modules and their composition. -/
def chart (a : Rank) : Small := @EnrichedCat.of V _ _ (Lower a)
  { Hom := fun x y ↦ hom C x.val y.val
    id := fun x ↦ eId V x.val
    comp := fun x y z ↦ eComp V x.val y.val z.val
    id_comp := fun x y ↦ e_id_comp V x.val y.val
    comp_id := fun x y ↦ e_comp_id V x.val y.val
    assoc := fun w x y z ↦ e_assoc V w.val x.val y.val z.val }

def inc (a : Rank) : chart a ⟶ original where
  obj x := x.val
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by simp; rfl

/-- Membership of the single original mark means that its entire classifier factors. -/
abbrev MarksAt (a : Rank) := { _w : Unit // ∃ k : arrow ⟶ chart a, k ≫ inc a = ψ }

instance (a : Rank) : IsEmpty (MarksAt a) := by
  constructor; rintro ⟨_,k,h⟩
  have e₀ := congrArg (fun F : arrow ⟶ original ↦ F.obj (left upper)) h
  have e₁ := congrArg (fun F : arrow ⟶ original ↦ F.obj (right upper)) h
  exact no_chart a ⟨e₀.symm.trans (k.obj (left upper)).property, e₁.symm.trans (k.obj (right upper)).property⟩

/-- There are no nonidentity transitions in this rank diagram. -/
def charts : Rank ⥤ Small where
  obj := chart
  map {a b} f := eqToHom (congrArg chart (show a = b from leOfHom f))
  map_id _ := rfl
  map_comp _ _ := by simp

/-- Keep the two lower charts separate by their original inclusions. -/
def originalCocone : Cocone charts where
  pt := original
  ι := { app := inc
         naturality := fun a b f ↦ by
           obtain rfl : a = b := leOfHom f
           change 𝟙 (chart a) ≫ inc a = inc a ≫ 𝟙 original
           simp }

/-- The genuine walking generator in the underlying ordinary category. -/
abbrev forward := (ForgetEnrichment.equivInverse V A).map edge

theorem q_inverts : IsIso (q.forget.map forward) := by
  rw [show q.forget.map forward = _ from lift_forget_map invert edge]; infer_instance

/-- Any A.3.5.1 interval whose right factor reflects ordinary isomorphisms
makes the images of the two original endpoints isomorphic in every attachment square. -/
theorem endpoints_iso {E T : Small} (i : arrow ⟶ E) (w : E ⟶ groupoid)
    [w.forget.ReflectsIsomorphisms] (fac : i ≫ w = q)
    (p : original ⟶ T) (t : E ⟶ T) (sq : ψ ≫ p = i ≫ t) :
    Nonempty (ForgetEnrichment.of V (p.obj (left separate)) ≅ ForgetEnrichment.of V (p.obj (right separate))) := by
  have iq : IsIso ((i ≫ w).forget.map forward) := fac.symm ▸ q_inverts
  have iw : IsIso (w.forget.map (i.forget.map forward)) := (NatIso.isIso_map_iff (i.forgetComp w) forward).1 iq
  have ii := isIso_of_reflects_iso (i.forget.map forward) w.forget
  have it : IsIso ((i ≫ t).forget.map forward) := (NatIso.isIso_map_iff (i.forgetComp t) forward).2
    (inferInstanceAs (IsIso (t.forget.map (i.forget.map forward))))
  have ip : IsIso ((ψ ≫ p).forget.map forward) := sq.symm ▸ it
  exact ⟨asIso ((ψ ≫ p).forget.map forward)⟩

/-- No descent on the original two lower charts can factor their two inclusions
once their endpoint images become isomorphic. -/
theorem no_descent {T : Small} (p : original ⟶ T)
    (iso : Nonempty (ForgetEnrichment.of V (p.obj (left separate)) ≅ ForgetEnrichment.of V (p.obj (right separate)))) :
    ¬ ∃ d : T ⟶ original, ∀ a, (inc a ≫ p) ≫ d = inc a := by
  rintro ⟨d,hd⟩
  have ends (a : Rank) : d.obj (p.obj (show C from a)) = (show C from a) :=
    congrArg (fun F : chart a ⟶ original ↦ F.obj (⟨a,rfl⟩ : Lower a)) (hd a)
  obtain ⟨e⟩ := iso
  have e' := (d.forget ⋙ ForgetEnrichment.equivFunctor V C).mapIso e
  exact not_iso ⟨eqToIso (ends false).symm ≪≫ e' ≪≫ eqToIso (ends true)⟩

/-- Even the existence part of the colimit property fails on the original chart cocone. -/
theorem not_isColimit {E T : Small} (i : arrow ⟶ E) (w : E ⟶ groupoid)
    [w.forget.ReflectsIsomorphisms] (fac : i ≫ w = q)
    (p : original ⟶ T) (t : E ⟶ T) (sq : ψ ≫ p = i ≫ t) :
    ¬ Nonempty (IsColimit (originalCocone.extend p)) := by
  rintro ⟨h⟩
  exact no_descent p (endpoints_iso i w fac p t sq) ⟨h.desc originalCocone, h.fac originalCocone⟩

end
end LeanFormalizations.LowerChartZeroMark
