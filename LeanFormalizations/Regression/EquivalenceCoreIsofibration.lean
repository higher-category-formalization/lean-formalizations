module

import LeanFormalizations

open CategoryTheory
open scoped Simplicial

private theorem intervalQuasicategory : (Δ[1] : SSet.{0}).Quasicategory := by
  let e := SSet.stdSimplex.isoNerve.{0} 1
  constructor
  intro d j f h0 hd
  obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h0 hd (f ≫ e.hom)
  exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩

-- The ordinary root import exposes both clauses on the walking arrow.
example :
    SSet.quasicategoryIsofibrations (SSet.equivalenceCore (Δ[1] : SSet.{0})).ι ∧
      (SSet.mapHomotopyCategory (SSet.equivalenceCore (Δ[1] : SSet.{0})).ι).ReflectsIsomorphisms := by
  let : (Δ[1] : SSet.{0}).Quasicategory := intervalQuasicategory
  exact ⟨SSet.quasicategoryIsofibrations_equivalenceCore_ι _,
    SSet.reflectsIsomorphisms_mapHomotopyCategory_equivalenceCore_ι _⟩
