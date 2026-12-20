module

import LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLifts
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory Limits EnrichedCategory MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLiftsTests

open RightMappingComparison SimplicialWalkingArrow SimplicialCategoryGenerators SimplicialComponents
attribute [local instance] enrichedFunctorCategory

noncomputable section

private abbrev pair := unitHoms Bool
private abbrev first : pointShape ⟶ pair := atObject false

-- The omitted object is isomorphic in the component category, and every local test
-- passes. Still, an enriched diagonal cannot hit the missing object on the nose.
example : (componentFunctor first).EssSurj ∧
    (∀ {K L : SSet.{0}} (i : K ⟶ L), HasLiftingProperty (walkingSimplicialArrow.map i) first) ∧
      ¬ HasLiftingProperty (fromEmpty pointShape) first := by
  refine ⟨⟨fun y ↦ ⟨of PUnit.unit, ⟨?_⟩⟩⟩, fun {K L} i ↦ ?_, ?_⟩
  · let u : (𝟙_ SSet.{0}) _⦋0⦌ := PUnit.unit
    exact ⟨homMk (C := pair) (x := (false : pair)) (y := (show pair from y)) u,
      homMk (C := pair) (x := (show pair from y)) (y := (false : pair)) u,
      by erw [homMk_comp, ← homMk_id (C := pair) (false : pair)]; rfl,
      by erw [homMk_comp, ← homMk_id (C := pair) (show pair from y)]; rfl⟩
  · apply (hasLiftingProperty_walkingArrow_iff i first).2
    intro x y
    change HasLiftingProperty i (𝟙 (𝟙_ SSet))
    infer_instance
  · intro h
    obtain ⟨_, he⟩ := (hasLiftingProperty_object_iff first).1 h true
    exact Bool.false_ne_true he

private def collapse : pair ⟶ pointShape.{0} where
  obj _ := PUnit.unit
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _

-- Two different objects can become equal. The hom lift does not require distinct marks.
example : generatingCofibrations.rlp collapse ∧ ¬ IsIso collapse := by
  constructor
  · refine (rlp_generatingCofibrations_iff collapse).2 ⟨?_, fun x y ↦ ?_⟩
    · rintro ⟨⟩; exact ⟨false, rfl⟩
    · exact rlp_of_isIso _ (𝟙 (𝟙_ SSet))
  · intro _
    have hinj := ((isIso_iff_bijective (objects.map collapse)).1 inferInstance).injective
    exact Bool.false_ne_true (hinj (a₁ := (false : pair)) (a₂ := (true : pair)) rfl)

-- An object-bijective enriched map whose forward hom is a non-isomorphic trivial fibration.
private abbrev j := terminal.from coherentIso.{0}
private abbrev forget := walkingSimplicialArrow.map j

example : generatingCofibrations.rlp forget ∧ ¬ IsIso (forget.map .source .target) := by
  constructor
  · refine (rlp_generatingCofibrations_iff forget).2 ⟨?_, ?_⟩
    · rintro (a | b)
      · exact ⟨.source, rfl⟩
      · exact ⟨.target, rfl⟩
    · rintro (a | b) (a | b)
      · exact rlp_of_isIso _ (𝟙 _)
      · exact coherentIso.rlp_terminal_from
      · exact rlp_of_isIso _ (𝟙 _)
      · exact rlp_of_isIso _ (𝟙 _)
  · change ¬ IsIso j
    intro _
    have eq : (const coherentIso.x₀ : Δ[0] ⟶ coherentIso.{0}) = const coherentIso.x₁ :=
      (cancel_mono j).mp (terminal.hom_ext _ _)
    exact Bool.false_ne_true (congrArg (fun m : Δ[0] ⟶ coherentIso.{0} ↦
      WalkingIso.equivBool ((m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0)) eq)

private abbrev face : (∂Δ[2] : SSet.{0}) ⟶ Δ[2] := ∂Δ[2].ι
private abbrev bad := walkingSimplicialArrow.map face

private theorem low {m : ℕ} (hm : m < 2) : HasLiftingProperty ∂Δ[m].ι face := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hb : Subcomplex.range b ≤ boundary 2 := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, boundary_obj_eq_univ m 2 hm]
    exact Set.mem_univ _
  let l := Subfunctor.lift b hb
  have h : l ≫ face = b := rfl
  exact CommSq.HasLift.mk' ⟨l, (cancel_mono face).mp (by rw [Category.assoc, h, sq.w]), h⟩

-- All objects, vertices, and edges are present. The missing two-simplex prevents
-- the identity square in dimension two from having an enriched diagonal.
example : Function.Surjective bad.obj ∧
    (∀ m : ℕ, m < 2 → HasLiftingProperty (walkingSimplicialArrow.map ∂Δ[m].ι) bad) ∧
    ¬ HasLiftingProperty (walkingSimplicialArrow.map face) bad := by
  refine ⟨?_, fun m hm ↦ ?_, ?_⟩
  · rintro (a | b)
    · exact ⟨.source, rfl⟩
    · exact ⟨.target, rfl⟩
  · apply (hasLiftingProperty_walkingArrow_iff _ bad).2
    rintro (a | b) (a | b)
    · exact (rlp_of_isIso (monomorphisms _) (𝟙 _)) _ (monomorphisms.infer_property _)
    · exact low hm
    · exact (rlp_of_isIso (monomorphisms _) (𝟙 _)) _ (monomorphisms.infer_property _)
    · exact (rlp_of_isIso (monomorphisms _) (𝟙 _)) _ (monomorphisms.infer_property _)
  · intro h
    let sq : CommSq (𝟙 _) face face (𝟙 _) := ⟨by simp⟩
    have hh : HasLiftingProperty face face := (hasLiftingProperty_walkingArrow_iff _ bad).1 h .source .target
    obtain ⟨d⟩ := (hh.sq_hasLift sq).exists_lift
    let z : (Δ[2] : SSet.{0}) _⦋2⦌ := stdSimplex.objMk .id
    let w : (∂Δ[2] : SSet.{0}) _⦋2⦌ := d.l.app (op ⦋2⦌) z
    have e : w.val = z := congrArg (fun k : (Δ[2] : SSet.{0}) ⟶ Δ[2] ↦ k.app (op ⦋2⦌) z) d.fac_right
    apply stdSimplex.notMem_boundary.{0} 2
    change z ∈ (boundary 2).obj _
    rw [← e]
    exact w.property

end
end LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLiftsTests
