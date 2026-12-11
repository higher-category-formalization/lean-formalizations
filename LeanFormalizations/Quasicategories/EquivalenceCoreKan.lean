module

public import LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

import LeanFormalizations.Quasicategories.LastOuterHornFilling
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Kan fibrancy of the equivalence core

A quasicategory in which every edge has both inverse triangles has fillers
for every horn. In degree one a degeneracy suffices. In higher degrees
the two outside indices use the special outer horn theorems, and the
interior indices use the quasicategory predicate. This proves the
sufficient direction of Riehl–Verity Corollary 1.1.15 in edge form and
gives Kan fibrancy of the equivalence core, as used in Corollary 1.1.16.

For the analogous Kan fibrancy argument, see Brendan Murphy's
[Apache-2.0 atoms-formal development](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/KanComplex.lean)
at commit `e37fd87c8cbf74b8447e5bdc11080afe75447019`.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private theorem exists_oneHornExtension {X : SSet.{u}} (i : Fin 2)
    (f : (Λ[1, i] : SSet.{u}) ⟶ X) :
    ∃ g : (Δ[1] : SSet.{u}) ⟶ X, (horn 1 i).ι ≫ g = f := by
  have hRev : i.rev ≠ i := by fin_cases i <;> decide
  let vertex := SSet.yonedaEquiv (horn.ι i i.rev hRev ≫ f)
  refine ⟨SSet.const vertex, horn.hom_ext' ?_⟩
  intro j hj
  have h : j = i.rev := by
    revert j
    fin_cases i <;> decide
  subst j
  rw [horn.ι_ι_assoc, SSet.comp_const, ← SSet.yonedaEquiv_symm_zero]
  exact SSet.yonedaEquiv.symm_apply_apply _

private theorem exists_higherHornExtension_of_invStruct {X : SSet.{u}} [X.Quasicategory]
    (hInv : ∀ e : X _⦋1⦌, Nonempty (Edge.mk' e).InvStruct)
    (n d : ℕ) (hd : 0 + n = d) (i : Fin (d + 3)) (f : (Λ[d + 2, i] : SSet.{u}) ⟶ X) :
    ∃ g : (Δ[d + 2] : SSet.{u}) ⟶ X, (horn (d + 2) i).ι ≫ g = f := by
  subst d
  by_cases hFirst : i = 0
  · subst i
    exact exists_firstOuterHornExtension_of_invStruct n f (hInv _)
  by_cases hLast : i = Fin.last (0 + n + 2)
  · subst i
    exact exists_lastOuterHornExtension_of_invStruct n f (hInv _)
  obtain ⟨g, hg⟩ := Quasicategory.hornFilling (Fin.pos_iff_ne_zero.mpr hFirst)
    (Fin.lt_last_iff_ne_last.mpr hLast) f
  exact ⟨g, hg.symm⟩

/-- A quasicategory whose every edge carries both inverse triangles is a Kan complex. -/
theorem kanComplex_of_quasicategory_of_invStruct {X : SSet.{u}} [X.Quasicategory]
    (hInv : ∀ e : X _⦋1⦌, Nonempty (Edge.mk' e).InvStruct) : X.KanComplex := by
  apply KanComplex.iff.mpr
  intro n i faces compatible
  obtain ⟨f, hFaces⟩ := compatible.exists_desc
  have hFill : ∃ g : (Δ[n + 1] : SSet.{u}) ⟶ X, (horn (n + 1) i).ι ≫ g = f := by
    cases n with
    | zero => exact exists_oneHornExtension i f
    | succ n => exact exists_higherHornExtension_of_invStruct hInv n n (Nat.zero_add n) i f
  obtain ⟨g, hg⟩ := hFill
  refine ⟨g, fun j hj ↦ ?_⟩
  rw [← horn.ι_ι i j hj, Category.assoc, hg]
  exact hFaces j hj

/-- The simplicial subset spanned by the equivalences of a quasicategory is Kan. -/
theorem kanComplex_equivalenceCore (X : SSet.{u}) [X.Quasicategory] :
    (equivalenceCore X : SSet.{u}).KanComplex := by
  let : (equivalenceCore X : SSet.{u}).Quasicategory := quasicategory_equivalenceCore X
  exact kanComplex_of_quasicategory_of_invStruct (fun e ↦ edge_invStruct_equivalenceCore (Edge.mk' e))

-- The core contains the nonidentity forward edge of the walking isomorphism and is Kan.
example : ∃ e : (equivalenceCore coherentIso.{u} : SSet.{u}) _⦋1⦌,
    e.val = coherentIso.hom.edge ∧ (equivalenceCore coherentIso.{u} : SSet.{u}).KanComplex := by
  refine ⟨⟨coherentIso.hom.edge, edge_mem_equivalenceCore_iff.mpr ?_⟩, rfl, kanComplex_equivalenceCore _⟩
  exact ⟨coherentIso.invStructHom.ofEq rfl⟩

end LeanFormalizations.Quasicategories
