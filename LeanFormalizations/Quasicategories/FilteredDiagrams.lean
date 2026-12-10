module

public import LeanFormalizations.Quasicategories.CardinalSmallness
public import LeanFormalizations.Quasicategories.SimplicialJoin
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Filtered quasicategories

HTT Definition 5.3.1.7 asks for an extension across the right cone on every
sufficiently small diagram shape. Example 5.3.1.9 obtains these extensions from
a retraction of the inclusion into the right cone on the whole quasicategory.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct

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

private theorem simplicialJoinInl_naturality {X X' Y Y' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    f ≫ simplicialJoinInl X' Y' =
      simplicialJoinInl X Y ≫ simplicialJoinBifunctor.map (f ×ₘ g) := by
  ext d x
  have h := congr_app (augmentedOrdinalSum.lanUnit.naturality
    ((externalProductBifunctor _ _ _).map (terminalAugmentation.map f ×ₘ terminalAugmentation.map g)))
      (AugmentedSimplexCategory.inclusion.op.obj d, op WithInitial.star)
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h (x, PUnit.unit)

/-- A retraction of the inclusion into the right cone gives extensions of all
small diagrams, as in the first assertion of HTT Example 5.3.1.9. -/
theorem isKappaFiltered_of_retract {C : SSet.{u}} [SSet.Quasicategory C] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (r : simplicialJoin C (Δ[0] : SSet.{u}) ⟶ C)
    (hr : simplicialJoinInl C Δ[0] ≫ r = 𝟙 C) : IsKappaFiltered C κ where
  quasicategory := inferInstance
  isRegular := hκ
  extend {_} _ f := by
    refine ⟨simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ r, ?_⟩
    rw [← Category.assoc, ← simplicialJoinInl_naturality, Category.assoc, hr, Category.comp_id]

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

end LeanFormalizations.Quasicategories
