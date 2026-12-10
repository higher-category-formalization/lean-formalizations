module

public import LeanFormalizations.Quasicategories.CardinalSmallness
public import LeanFormalizations.Quasicategories.SimplicialJoin
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Filtered quasicategories

HTT Definition 5.3.1.7 asks for an extension across the right cone on every
sufficiently small diagram shape. Example 5.3.1.9 obtains these extensions from
a retraction of the inclusion into the right cone on the whole quasicategory.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace LeanFormalizations.Quasicategories

/-- A quasicategory is `κ`-filtered if `κ` is regular and every `κ`-small
diagram admits an extension across its right cone. -/
structure IsKappaFiltered (C : SSet.{u}) (κ : Cardinal.{v}) : Prop where
  quasicategory : SSet.Quasicategory C
  isRegular : κ.IsRegular
  extend {K : SSet.{u}} (hK : IsKappaSmall K κ) (f : K ⟶ C) :
    ∃ g : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C, simplicialJoinInl K Δ[0] ≫ g = f

/-- Filteredness is `ℵ₀`-filteredness. -/
abbrev IsFiltered (C : SSet.{u}) : Prop :=
  IsKappaFiltered C Cardinal.aleph0.{u}

/-- Filtered quasicategories admit right-cone extensions of all finite diagrams. -/
theorem isFiltered_iff (C : SSet.{u}) :
    IsFiltered C ↔ SSet.Quasicategory C ∧
      ∀ (K : SSet.{u}), K.Finite → ∀ f : K ⟶ C,
        ∃ g : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C, simplicialJoinInl K Δ[0] ≫ g = f := by
  constructor
  · intro h
    exact ⟨h.quasicategory, fun K hK f ↦ h.extend ((isKappaSmall_aleph0_iff K).2 hK) f⟩
  · rintro ⟨hC, h⟩
    exact ⟨hC, Cardinal.isRegular_aleph0, fun {K} hK f ↦ h K ((isKappaSmall_aleph0_iff K).1 hK) f⟩

/-- A retraction of the inclusion into the right cone gives extensions of all
small diagrams, as in the first assertion of HTT Example 5.3.1.9. -/
theorem isKappaFiltered_of_retract {C : SSet.{u}} [SSet.Quasicategory C] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (r : simplicialJoin C (Δ[0] : SSet.{u}) ⟶ C)
    (hr : simplicialJoinInl C Δ[0] ≫ r = 𝟙 C) : IsKappaFiltered C κ where
  quasicategory := inferInstance
  isRegular := hκ
  extend {_} _ f := by
    refine ⟨simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ r, ?_⟩
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hr, Category.comp_id]

/-- The walking arrow is `κ`-filtered. Its right cone retracts onto the arrow
by sending the new vertex to the target. -/
theorem isKappaFiltered_stdSimplexOne {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered (Δ[1] : SSet.{u}) κ := by
  let e := SSet.stdSimplex.isoNerve.{u} 1
  have : SSet.Quasicategory (Δ[1] : SSet.{u}) :=
    ⟨fun _ _ f h0 hn ↦ by
      obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h0 hn (f ≫ e.hom)
      exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩⟩
  refine isKappaFiltered_of_retract hκ
    ((simplicialJoinStdIso 1 0).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) ?_
  rw [← Category.assoc, simplicialJoinStdIso_inl, ← SSet.stdSimplex.map_comp,
    ← SSet.stdSimplex.map_id]
  congr 1
  ext i
  fin_cases i <;> decide

/-- A simplicial retract of a `κ`-filtered quasicategory is `κ`-filtered. -/
theorem IsKappaFiltered.of_retract {C D : SSet.{u}} {κ : Cardinal.{v}} (hD : IsKappaFiltered D κ)
    (s : C ⟶ D) (r : D ⟶ C) (hr : s ≫ r = 𝟙 C) : IsKappaFiltered C κ where
  quasicategory := by
    have : SSet.Quasicategory D := hD.quasicategory
    constructor
    intro n i f h₀ hₙ
    obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h₀ hₙ (f ≫ s)
    refine ⟨g ≫ r, ?_⟩
    rw [← Category.assoc, ← hg, Category.assoc, hr, Category.comp_id]
  isRegular := hD.isRegular
  extend hK f := by
    obtain ⟨g, hg⟩ := hD.extend hK (f ≫ s)
    refine ⟨g ≫ r, ?_⟩
    rw [← Category.assoc, hg, Category.assoc, hr, Category.comp_id]

/-- A `κ`-filtered quasicategory is filtered at every regular cardinal at most `κ`. -/
theorem IsKappaFiltered.of_le {C : SSet.{u}} {κ κ' : Cardinal.{v}} (hC : IsKappaFiltered C κ)
    (hκ' : κ'.IsRegular) (hκ : κ' ≤ κ) : IsKappaFiltered C κ' where
  quasicategory := hC.quasicategory
  isRegular := hκ'
  extend hK f := hC.extend (HasCardinalLT.of_le hK hκ) f

/-- Simplicial isomorphisms preserve filteredness, the isomorphism case of
HTT Remark 5.3.1.11. -/
theorem isKappaFiltered_iff_of_iso {C D : SSet.{u}} (e : C ≅ D) (κ : Cardinal.{v}) :
    IsKappaFiltered C κ ↔ IsKappaFiltered D κ :=
  ⟨fun h ↦ h.of_retract e.inv e.hom e.inv_hom_id, fun h ↦ h.of_retract e.hom e.inv e.hom_inv_id⟩

-- A vertex retract of the walking arrow is filtered at ℵ₀ by comparison with κ.
example {κ : Cardinal.{u}} (hκ : κ.IsRegular) : IsFiltered (Δ[0] : SSet.{u}) := by
  let s : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)
  let r : (Δ[1] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have hr : s ≫ r = 𝟙 (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  exact ((isKappaFiltered_stdSimplexOne hκ).of_retract s r hr).of_le
    Cardinal.isRegular_aleph0 hκ.aleph0_le

end LeanFormalizations.Quasicategories
