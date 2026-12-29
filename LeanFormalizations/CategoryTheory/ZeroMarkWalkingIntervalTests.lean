module

import LeanFormalizations.CategoryTheory.ZeroMarkWalkingInterval

open CategoryTheory Limits MonoidalCategory EnrichedCategory
open LeanFormalizations.IntegerHomEnrichment LeanFormalizations.RankZeroMark LeanFormalizations.LowerChartZeroMark
open scoped LeanFormalizations.IntegerHomEnrichment

namespace LeanFormalizations.LowerChartZeroMarkTests
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] strictCategory

-- The forward coefficient really is 1 before classification. It becomes 0 in
-- the marked category, but remains 1 in the strict walking isomorphism.
example : (unitBlock upper _ _ (by decide : false ≤ true)).hom edge = (1 : ℤ) ∧
    (ψ.map (left upper) (right upper)) edge = 0 ∧
    (unitBlock connected (left connected) (right connected) trivial).hom ((q.map _ _) edge) = (1 : ℤ) := by
  exact ⟨rfl,zeroMark_edge,rfl⟩

-- The source and target ranks *do* provide charts for one-object marks. Take
-- the functor reading every old coefficient in the single endomorphism ring.
private def toLeft : A ⥤ C where
  obj _ := left separate
  map f := ⟨f.val, Or.inr rfl⟩
instance : toLeft.Additive where map_add := by intros; rfl
private abbrev supported : arrow ⟶ original := lift (C := A) (D := C) toLeft
private def inLeft : arrow ⟶ chart false where
  obj _ := (⟨left separate,rfl⟩ : Lower false)
  map x y := supported.map x y
  map_id x := supported.map_id x
  map_comp x y z := supported.map_comp x y z

example : (∃ k : arrow ⟶ chart false, k ≫ inc false = supported) ∧
    ¬ ∃ k : arrow ⟶ chart true, k ≫ inc true = supported := by
  constructor
  · exact ⟨inLeft, EnrichedFunctor.ext V (fun _ ↦ rfl) (fun _ _ ↦ by change (_ ≫ 𝟙 _) ≫ 𝟙 _ = _; simp; rfl)⟩
  · rintro ⟨k,h⟩
    have eq := congrArg (fun F : arrow ⟶ original ↦ F.obj (left upper)) h
    exact Bool.false_ne_true (eq.symm.trans (k.obj (left upper)).property)

-- Original scalars are not collapsed by the lower inclusion. The *same*
-- scalars are collapsed by the old leg of the exhibited global pushout.
private abbrev x : chart false := (⟨left separate,rfl⟩ : Lower false)
example : let id₁ := (𝟙 (left separate) : left separate ⟶ left separate)
    (inc false).map x x id₁ ≠ (inc false).map x x 0 ∧ oldLeg.map _ _ id₁ = oldLeg.map _ _ 0 := by
  intro id₁
  exact ⟨id_ne_zero _, Subsingleton.elim (α := ↥(⊥ : AddSubgroup ℤ)) _ _⟩

-- No isomorphism to *any* independently chosen colimit of the local diagram.
example {s : Cocone charts} (hs : IsColimit s) : ¬ Nonempty (s.pt ≅ killed) := by
  rintro ⟨e⟩; exact not_iso_colimits ⟨originalIsColimit.coconePointUniqueUpToIso hs ≪≫ e⟩

end
end LeanFormalizations.LowerChartZeroMarkTests
