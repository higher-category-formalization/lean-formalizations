module

public import LeanFormalizations.Quasicategories.FilteredSimplicialSets
public import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered

import LeanFormalizations.Quasicategories.SimplicialCardinalPresentability

/-!
# Strict filtered colimits of filtered quasicategories

Filtered colimits of quasicategories, computed in simplicial sets, are
quasicategories. If all stages are filtered as quasicategories, then so is the
colimit. Horns factor through a stage by finite presentability. For a regular
`κ`, `κ`-presentability gives the analogous factorization of `κ`-small
diagrams in a `κ`-filtered colimit. These are the strict colimit steps of
HTT Proposition 5.3.1.19.
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u v w

namespace LeanFormalizations.Quasicategories

section AlephZero

variable {J : Type v} [Category.{w} J] [CategoryTheory.IsFiltered J] [EssentiallySmall.{u} J]
  {F : J ⥤ SSet.{u}} {c : Cocone F}

private theorem exists_factor_of_finite (hc : IsColimit c) {K : SSet.{u}} [K.Finite]
    (d : K ⟶ c.pt) : ∃ (j : J) (f : K ⟶ F.obj j), f ≫ c.ι.app j = d := by
  let : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  let : IsCardinalFiltered J Cardinal.aleph0.{u} := (isCardinalFiltered_aleph0_iff.{u} J).2 inferInstance
  exact exists_factor_of_isKappaSmall hc ((isKappaSmall_aleph0_iff K).2 inferInstance) d

/-- A filtered colimit of quasicategories in simplicial sets is a quasicategory. -/
theorem quasicategory_of_filtered_isColimit (hc : IsColimit c)
    (hF : ∀ j, (F.obj j).Quasicategory) : c.pt.Quasicategory := by
  constructor
  intro n i d h₀ hₙ
  obtain ⟨j, d', hd'⟩ := exists_factor_of_finite hc d
  let : (F.obj j).Quasicategory := hF j
  obtain ⟨f, hf⟩ := SSet.Quasicategory.hornFilling h₀ hₙ d'
  exact ⟨f ≫ c.ι.app j, by rw [← Category.assoc, ← hf, hd']⟩

/-- A filtered colimit of filtered quasicategories in simplicial sets is
filtered at `ℵ₀` (the strict colimit step of HTT Proposition 5.3.1.19). -/
theorem isFiltered_of_filtered_isColimit (hc : IsColimit c)
    (hF : ∀ j, IsFiltered (F.obj j)) : IsFiltered c.pt := by
  apply (isFiltered_iff c.pt).2
  refine ⟨quasicategory_of_filtered_isColimit hc (fun j => (hF j).quasicategory), ?_⟩
  intro K hK d
  let : K.Finite := hK
  obtain ⟨j, d', hd'⟩ := exists_factor_of_finite hc d
  obtain ⟨g, hg⟩ := (hF j).extend ((isKappaSmall_aleph0_iff K).2 hK) d'
  exact ⟨g ≫ c.ι.app j, by rw [← Category.assoc, hg, hd']⟩

end AlephZero

variable {J : Type v} [Category.{w} J] [EssentiallySmall.{u} J]
  {F : J ⥤ SSet.{u}} {c : Cocone F}

/-- An ordinary `κ`-filtered colimit of `κ`-filtered quasicategories,
computed in simplicial sets, is a `κ`-filtered quasicategory. -/
theorem isKappaFiltered_of_cardinalFiltered_isColimit {κ : Cardinal.{u}}
    [Fact κ.IsRegular] [IsCardinalFiltered J κ] (hc : IsColimit c)
    (hF : ∀ j, IsKappaFiltered (F.obj j) κ) : IsKappaFiltered c.pt κ := by
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  refine ⟨quasicategory_of_filtered_isColimit hc (fun j => (hF j).quasicategory), Fact.out, ?_⟩
  intro K hK d
  obtain ⟨j, d', hd'⟩ := exists_factor_of_isKappaSmall hc hK d
  obtain ⟨g, hg⟩ := (hF j).extend hK d'
  exact ⟨g ≫ c.ι.app j, by rw [← Category.assoc, hg, hd']⟩

/-- A simplicial set categorically equivalent to a strict `κ`-filtered
colimit of `κ`-filtered quasicategories is `κ`-filtered. -/
theorem isKappaFilteredSimplicialSet_of_cardinalFiltered_isColimit {κ : Cardinal.{u}}
    [Fact κ.IsRegular] [IsCardinalFiltered J κ] (hc : IsColimit c)
    (hF : ∀ j, IsKappaFiltered (F.obj j) κ) {X : SSet.{u}} {f : X ⟶ c.pt}
    (hf : SSet.categoricalEquivalences f) : IsKappaFilteredSimplicialSet X κ :=
  ⟨c.pt, f, hf, isKappaFiltered_of_cardinalFiltered_isColimit hc hF⟩

end LeanFormalizations.Quasicategories
