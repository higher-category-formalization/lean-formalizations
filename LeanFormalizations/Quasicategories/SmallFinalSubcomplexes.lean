/-
Copyright (c) 2026 The Lean Formalizations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Lean Formalizations contributors
-/
module

public import LeanFormalizations.Quasicategories.FilteredPosets
public import LeanFormalizations.Quasicategories.RightConeCodiscreteLabels

/-!
# The filtered poset of small final subcomplexes

HTT Proposition 5.3.1.18 first enlarges small subcomplexes in the product with a
codiscrete nerve. The monic image of the right cone is still small and contains
a strongly final vertex. These stages, ordered by inclusion, form a filtered
poset and cover the product.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

/-- Small subcomplexes that have a strongly final vertex, ordered by inclusion. -/
abbrev SmallFinalSubcomplex (X : SSet.{u}) (κ : Cardinal.{v}) :=
  { A : X.Subcomplex // IsKappaSmall (A : SSet.{u}) κ ∧
      ∃ z : (A : SSet.{u}) _⦋0⦌, IsFinal A z }

variable {C : SSet.{u}} {D : Type u} {κ : Cardinal.{u}}

/-- Every small subcomplex of the codiscrete product lies in a small final subcomplex. -/
theorem IsKappaFiltered.exists_le_smallFinalSubcomplex (hC : IsKappaFiltered C κ)
    (hD : κ ≤ Cardinal.mk D) (A : (C ⊗ nerve (Codiscrete D)).Subcomplex)
    (hA : IsKappaSmall (A : SSet.{u}) κ) :
    ∃ B : SmallFinalSubcomplex (C ⊗ nerve (Codiscrete D)) κ, A ≤ B.val := by
  obtain ⟨q, hq, hbase, hsmall, _⟩ := hC.exists_mono_rightCone_codiscrete hA hD A.ι
  let : Mono q := hq
  refine ⟨⟨Subcomplex.range q, hsmall, _, isFinal_rightConeRangeApex q⟩, ?_⟩
  intro d x hx
  exact ⟨(simplicialJoinInl A Δ[0]).app d ⟨x, hx⟩,
    ConcreteCategory.congr_hom (congr_app hbase d) ⟨x, hx⟩⟩

/-- The nerve of the inclusion poset of small final subcomplexes is `κ`-filtered. -/
theorem IsKappaFiltered.nerve_smallFinalSubcomplex (hC : IsKappaFiltered C κ)
    (hD : κ ≤ Cardinal.mk D) :
    IsKappaFiltered (nerve (SmallFinalSubcomplex (C ⊗ nerve (Codiscrete D)) κ)) κ := by
  apply isKappaFiltered_nerve_of_upperBounds hC.isRegular
  intro S hS
  let : Fact κ.IsRegular := ⟨hC.isRegular⟩
  let stage (a : S) := a.val.val
  obtain ⟨b, hb⟩ := hC.exists_le_smallFinalSubcomplex hD (⨆ a : S, stage a)
    (IsKappaSmall.iSup stage hS fun a ↦ a.val.property.1)
  exact ⟨b, fun a ha ↦ (le_iSup stage ⟨a, ha⟩).trans hb⟩

/-- Every simplex of the codiscrete product belongs to a small final stage. -/
theorem IsKappaFiltered.exists_mem_smallFinalSubcomplex (hC : IsKappaFiltered C κ)
    (hD : κ ≤ Cardinal.mk D) {n : ℕ} (x : (C ⊗ nerve (Codiscrete D)) _⦋n⦌) :
    ∃ A : SmallFinalSubcomplex (C ⊗ nerve (Codiscrete D)) κ, x ∈ A.val.obj (op ⦋n⦌) := by
  have hΔ : IsKappaSmall (Δ[n] : SSet.{u}) κ :=
    ((isKappaSmall_aleph0_iff _).2 inferInstance).of_le hC.isRegular.aleph0_le
  obtain ⟨A, hA⟩ := hC.exists_le_smallFinalSubcomplex hD (Subcomplex.ofSimplex x)
    (hasCardinalLT_nonDegenerate_of_epi (Subcomplex.toOfSimplex x) hΔ)
  exact ⟨A, (Subcomplex.ofSimplex_le_iff x A.val).1 hA⟩

/-- The union of all small final stages is the entire codiscrete product. -/
theorem IsKappaFiltered.iSup_smallFinalSubcomplex (hC : IsKappaFiltered C κ)
    (hD : κ ≤ Cardinal.mk D) :
    (⨆ A : SmallFinalSubcomplex (C ⊗ nerve (Codiscrete D)) κ, A.val) = ⊤ := by
  apply top_unique
  rintro ⟨⟨n⟩⟩ x _
  obtain ⟨A, hx⟩ := hC.exists_mem_smallFinalSubcomplex hD x
  exact (le_iSup Subtype.val A) _ hx

end LeanFormalizations.Quasicategories

end
