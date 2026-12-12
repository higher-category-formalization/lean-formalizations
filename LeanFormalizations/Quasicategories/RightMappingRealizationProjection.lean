module

public import LeanFormalizations.Quasicategories.RightMappingCoherentWeightIso
public import LeanFormalizations.Quasicategories.SubdivisionQuotientDeformation
import LeanFormalizations.Quasicategories.SimplicialLeftAdjointMonomorphisms
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveAdjunction

/-!
# The maximum projection of the coherent right mapping realization

In [HTT Proposition 2.2.2.7](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L303-L344)
the projection from Q-realization to the identity is induced by the maximum
on subdivision. We prove inversion in the Kan homotopy category and the
preservation properties used in Proposition 2.2.2.9. The comparison from
Q-realization of a right mapping space to the coherent Hom is a separate map.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories
open RightMappingComparison CoherentWeight MixedPathQuotient

noncomputable section
attribute [local instance] enrichedFunctorCategory

variable {R : SSet.{u} ⥤ SCat.{u}} (v : R ⋙ objects ≅ vertices)
  (e : SSet.stdSimplex ⋙ R ≅ ordinals) (h : Preserves R)

/-- Project the actual forward Hom weight to the standard simplex by maximum. -/
def rightMappingCoherentWeightProjection :
    rightMappingCoherentWeight R v ⟶ SSet.stdSimplex :=
  (rightMappingCoherentWeightIso v e h).hom ≫ subdivisionQuotientProjection

/-- On a mixed path, first delete the tip, then take the last vertex. -/
theorem rightMappingCoherentWeightProjection_mixed {n : ℕ} (i : Fin (n + 1)) :
    homMap (RightMappingWeightPushout.coneLeg e n) (coneLeg_obj_pt v e i)
      (coneLeg_obj_tip v e n) ≫ (rightMappingCoherentWeightProjection v e h).app ⦋n⦌ =
      chain i ≫ subdivisionLastVertex.app ⦋n⦌ := by
  erw [rightMappingCoherentWeightProjection, NatTrans.comp_app, ← Category.assoc,
    rightMappingCoherentWeightIso_mixed, toQuotient, Category.assoc]

/-- Every subdivision simplex represents a coherent simplex via the inverse
weight isomorphism. Projection takes its vertexwise maxima. -/
theorem rightMappingCoherentWeightProjection_subdivision :
    subdivisionCollapseQuotientMap ≫ (rightMappingCoherentWeightIso v e h).inv ≫
      rightMappingCoherentWeightProjection v e h = subdivisionLastVertex := by
  rw [rightMappingCoherentWeightProjection, Iso.inv_hom_id_assoc,
    subdivisionCollapseQuotientMap_projection]

/-- The natural projection from Q-realization to the identity. -/
def rightMappingRealizationProjection : rightMappingRealization R v ⟶ 𝟭 SSet.{u} :=
  simplicialWeightRealizationProjection (rightMappingCoherentWeightProjection v e h)

/-- On the generator indexed by a simplex a, project the weight and apply a. -/
theorem rightMappingRealizationProjection_generator {d : SimplexCategory} {X : SSet.{u}}
    (a : SSet.stdSimplex.obj d ⟶ X) :
    (rightMappingRealizationStdSimplexIso R v).inv.app d ≫
      (rightMappingRealization R v).map a ≫ (rightMappingRealizationProjection v e h).app X =
      (rightMappingCoherentWeightProjection v e h).app d ≫ a := by
  rw [(rightMappingRealizationProjection v e h).naturality a, Functor.id_map,
    ← Category.assoc]
  exact congrArg (· ≫ a) (simplicialWeightRealizationProjection_simplex
    (rightMappingCoherentWeightProjection v e h) d)

/-- Kan replacement inverts the maximum projection on every Q-realization. -/
theorem isIso_map_rightMappingRealizationProjection (X : SSet.{u}) :
    IsIso (toKanHomotopyCategory.map ((rightMappingRealizationProjection v e h).app X)) := by
  refine isIso_map_simplicialWeightRealizationProjection
    (rightMappingCoherentWeightProjection v e h) (fun n ↦ ?_) X
  rw [rightMappingCoherentWeightProjection, NatTrans.comp_app, Functor.map_comp,
    isIso_comp_left_iff]
  exact SubdivisionCollapseQuotient.isIso_map_projection toKanHomotopyCategory
    (fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi) n

/-- After Kan replacement, Q-realization is naturally isomorphic to the identity. -/
def rightMappingRealizationKanIso :
    rightMappingRealization R v ⋙ toKanHomotopyCategory ≅ toKanHomotopyCategory :=
  NatIso.ofComponents (fun X ↦ by
    let := isIso_map_rightMappingRealizationProjection v e h X
    exact asIso (toKanHomotopyCategory.map ((rightMappingRealizationProjection v e h).app X)))
    (by
      intro X Y f
      exact (Functor.whiskerRight (rightMappingRealizationProjection v e h)
        toKanHomotopyCategory).naturality f)

include e h in
/-- Q-realization preserves and reflects maps inverted by Kan replacement. -/
theorem isIso_map_rightMappingRealization_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsIso (toKanHomotopyCategory.map ((rightMappingRealization R v).map f)) ↔
      IsIso (toKanHomotopyCategory.map f) :=
  NatIso.isIso_map_iff (rightMappingRealizationKanIso v e h) f

include e h in
/-- Q-realization preserves monomorphisms. -/
theorem preservesMonomorphisms_rightMappingRealization :
    (rightMappingRealization R v).PreservesMonomorphisms :=
  preservesMonomorphisms_of_projection
    (CompleteSegalSpaces.simplicialWeightsYonedaAdjunction (rightMappingCoherentWeight R v))
    (rightMappingRealizationProjection v e h)

end
end LeanFormalizations.Quasicategories
