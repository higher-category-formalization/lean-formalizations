module

public import LeanFormalizations.Quasicategories.EquivalenceCoreKan

import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.RightFibrationEdgeInverses
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# The universal property of the equivalence core

The projection of a Kan complex to the point is a right fibration.
Reflecting the inverse data of the identity on the point gives inverse
data on every edge of the Kan complex. A map out of it therefore lands
in the equivalence core, and the core inclusion gives uniqueness.
For a quasicategory the core is itself Kan, so it is the greatest Kan
simplicial subcomplex.

This is the maximal Kan subcomplex of Riehl–Verity's discussion before
Corollary 1.1.16. The argument follows the analogous lemmas in Brendan Murphy's
[Isofibration.lean](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/Isofibration.lean)
and [KanComplex.lean](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/KanComplex.lean)
in the Apache-2.0 atoms-formal development at commit `e37fd87c8cbf74b8447e5bdc11080afe75447019`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace SSet

open LeanFormalizations.Quasicategories

private theorem nonempty_invStruct_of_kanComplex {K : SSet.{u}} [K.KanComplex]
    (e : K _⦋1⦌) : Nonempty (Edge.mk' e).InvStruct := by
  have hFib : fibrations SSet.{u} (terminal.from K) :=
    (HomotopicalAlgebra.fibration_iff _).1 inferInstance
  rw [kanFibrations_eq_left_inf_right] at hFib
  let v := (terminal.from K).app _ (K.δ 1 e)
  have hEdge : (Edge.id v).edge = ((Edge.mk' e).map (terminal.from K)).edge :=
    SSet.yonedaEquiv.symm.injective (terminal.hom_ext _ _)
  exact rightFibrations_reflect_edgeInvStruct hFib.2 (Edge.mk' e)
    ⟨(Edge.InvStruct.invStructId v).ofEq hEdge⟩

/-- A simplicial map from a Kan complex has range in the equivalence core of its target. -/
theorem range_le_equivalenceCore_of_kanComplex {K X : SSet.{u}} [K.KanComplex] (f : K ⟶ X) :
    Subcomplex.range f ≤ equivalenceCore X := by
  rintro n _ ⟨σ, rfl⟩ θ
  obtain ⟨inv⟩ := nonempty_invStruct_of_kanComplex (K.map θ.op σ)
  exact ⟨(inv.map f).ofEq (NatTrans.naturality_apply f θ.op σ)⟩

/-- Maps from a Kan complex factor uniquely through the equivalence core.
The forward map composes with the actual core inclusion. -/
@[expose]
def equivalenceCoreLiftEquiv (K X : SSet.{u}) [K.KanComplex] :
    (K ⟶ (equivalenceCore X : SSet.{u})) ≃ (K ⟶ X) where
  toFun f := f ≫ (equivalenceCore X).ι
  invFun f := Subcomplex.lift f (range_le_equivalenceCore_of_kanComplex f)
  left_inv f := (cancel_mono (equivalenceCore X).ι).1
    (Subcomplex.lift_ι (f ≫ (equivalenceCore X).ι) _)
  right_inv f := Subcomplex.lift_ι f _

/-- The equivalence core of a quasicategory is its greatest Kan subcomplex. -/
theorem isGreatest_kanSubcomplex_equivalenceCore (X : SSet.{u}) [X.Quasicategory] :
    IsGreatest {A : X.Subcomplex | (A : SSet.{u}).KanComplex} (equivalenceCore X) := by
  refine ⟨kanComplex_equivalenceCore X, ?_⟩
  intro A hA n x hx
  let : (A : SSet.{u}).KanComplex := hA
  exact range_le_equivalenceCore_of_kanComplex A.ι n ⟨⟨x, hx⟩, rfl⟩

-- The inclusion of the core containing the walking forward edge factors through that core.
example :
    let C := equivalenceCore coherentIso.{u}
    ∃ l : (C : SSet.{u}) ⟶ (C : SSet.{u}), l ≫ C.ι = C.ι ∧
      ∃ e : (C : SSet.{u}) _⦋1⦌, (l.app _ e).val = coherentIso.hom.edge := by
  let C := equivalenceCore coherentIso.{u}
  let : (C : SSet.{u}).KanComplex := kanComplex_equivalenceCore coherentIso
  let e : (C : SSet.{u}) _⦋1⦌ :=
    ⟨coherentIso.hom.edge, edge_mem_equivalenceCore_iff.mpr ⟨coherentIso.invStructHom.ofEq rfl⟩⟩
  let comparison := equivalenceCoreLiftEquiv (C : SSet.{u}) coherentIso
  have h : comparison (comparison.symm C.ι) = C.ι := comparison.apply_symm_apply _
  refine ⟨comparison.symm C.ι, h, e, ?_⟩
  exact ConcreteCategory.congr_hom (congr_app h (op ⦋1⦌)) e

end SSet
