module

import LeanFormalizations.InfinityCosmos.RelativeCellMatching
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
A relative one-cell matching test with a nonidentity base map. A stage-0
label survives into the matching object but is forgotten by its map into
the Leibniz pullback. A different label is forgotten by the Leibniz map.
-/

open CategoryTheory Limits
open LeanFormalizations.InfinityCosmos

namespace RelativeCellMatchingNonidentityBaseGuard

private abbrev Pairs := Bool × Bool
private abbrev Triples := Bool × Bool × Bool
private abbrev Quadruples := Bool × Bool × Bool × Bool

private abbrev drop {T : Type} : T ⟶ (PUnit : Type) := TypeCat.ofHom (fun _ => PUnit.unit)
private abbrev fst₂ : Pairs ⟶ Bool := TypeCat.ofHom Prod.fst
private abbrev snd₂ : Pairs ⟶ Bool := TypeCat.ofHom Prod.snd
private abbrev fst₃ : Triples ⟶ Bool := TypeCat.ofHom (fun t => t.1)
private abbrev snd₃ : Triples ⟶ Bool := TypeCat.ofHom (fun t => t.2.1)
private abbrev thd₃ : Triples ⟶ Bool := TypeCat.ofHom (fun t => t.2.2)
private abbrev pair₃ : Triples ⟶ Pairs := TypeCat.ofHom (fun t => (t.1, t.2.1))
private abbrev base : Triples ⟶ Pairs := TypeCat.ofHom (fun t => (t.1, t.2.2))
private abbrev oldStage : Quadruples ⟶ Pairs := TypeCat.ofHom (fun t => (t.1, t.2.1))
private abbrev cell : Quadruples ⟶ Triples := TypeCat.ofHom (fun t => (t.1, t.2.2))
private abbrev comparison : Quadruples ⟶ Triples :=
  TypeCat.ofHom (fun t => (t.1, t.2.1, t.2.2.1))

-- F₁ is the pullback of F₀ = {(x,k)} and FCell = {(x,y,z)} over the first bit.
private theorem sourceAttachment : IsPullback oldStage cell fst₂ fst₃ := by
  refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩
  · intro a b h
    have hx : a.1 = b.1 := congrArg (fun t : Pairs => t.1) h.1
    have hk : a.2.1 = b.2.1 := congrArg (fun t : Pairs => t.2) h.1
    have hc : ((a.1, a.2.2) : Triples) = (b.1, b.2.2) := h.2
    have hyz := congrArg (fun t : Triples => t.2) hc
    exact Prod.ext hx (Prod.ext hk hyz)
  · rintro ⟨x, k⟩ ⟨x', y, z⟩ h
    change x = x' at h
    subst x'
    exact ⟨(x, k, y, z), rfl, rfl⟩

private theorem targetAttachment :
    IsPullback (drop : Bool ⟶ PUnit) (𝟙 Bool) (𝟙 PUnit) drop := by
  refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩
  · intro _ _ h
    exact h.2
  · intro x y _
    cases x
    exact ⟨y, rfl, rfl⟩

-- M has (x,k,y) while L has (x,y), both using their literal pullback projections.
private theorem matchingPullback : IsPullback pair₃ thd₃ drop drop := by
  refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩
  · intro a b h
    have hx : a.1 = b.1 := congrArg (fun t : Pairs => t.1) h.1
    have hk : a.2.1 = b.2.1 := congrArg (fun t : Pairs => t.2) h.1
    exact Prod.ext hx (Prod.ext hk h.2)
  · rintro ⟨x, k⟩ y _
    exact ⟨(x, k, y), rfl, rfl⟩

private theorem leibnizPullback : IsPullback fst₂ snd₂ drop drop := by
  refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩
  · intro a b h
    exact Prod.ext h.1 h.2
  · intro x y _
    exact ⟨(x, y), rfl, rfl⟩

-- The same typed domain/codomain admit different projections: dropping the
-- old-stage label is not the Leibniz map, which drops the last cell label.
private theorem nonidentityBaseMatching :
    IsPullback comparison cell base pair₃ ∧
      ¬ Function.Injective base ∧ base ≠ pair₃ := by
  refine ⟨?_, ?_, ?_⟩
  · exact isPullback_relativeCellMatching (cCell := snd₃)
      sourceAttachment targetAttachment matchingPullback leibnizPullback
      rfl rfl rfl rfl rfl rfl rfl
  · intro h
    have hPairs : (false, false, false) = (false, true, false) := h (by rfl)
    exact Bool.false_ne_true (congrArg (fun t : Triples => t.2.1) hPairs)
  · intro h
    have hAt := types_congr_hom h (false, false, true)
    exact (by decide : true ≠ false) (congrArg Prod.snd hAt)

end RelativeCellMatchingNonidentityBaseGuard
