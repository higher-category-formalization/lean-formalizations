module

public import LeanFormalizations.Quasicategories.MarkedRealizationAdjunction

/-!
# Right mapping spaces of simplicial nerves

[HTT Proposition 2.2.2.13](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L388-L404)
identifies right mapping spaces in the nerve with Q-singular complexes of
enriched Homs. The forward map is the transpose of the comparison followed
by the enriched counit, as used in
[§2.2.4](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L819-L853).
The marked realization adjunction and the description of enriched functors
from the realized cone show directly that this map is bijective in every degree.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories
open RightMappingComparison CoherentWeight
attribute [local instance] enrichedFunctorCategory

noncomputable section

variable {R : SSet.{u} ⥤ SCat.{u}} (v : R ⋙ objects ≅ vertices)
  {N : SCat.{u} ⥤ SSet.{u}} (adj : R ⊣ N)
  (e : SSet.stdSimplex ⋙ R ≅ ordinals) (h : Preserves R)
  {C D : SCat.{u}} (x y : (N.obj C) _⦋0⦌)

/-- Send a marked simplex of the nerve to the forward Hom action of its adjoint. -/
def nerveRightMappingSimplexEquiv (d : SimplexCategory) :
    (rightMappingSpace x y).obj (op d) ≃ ((rightMappingCoherentWeight R v).obj d ⟶
      ((adj.counit.app C).obj (vertex R v x) ⟶[SSet.{u}]
        (adj.counit.app C).obj (vertex R v y))) :=
  ((rightMappingSpaceSimplexEquiv d x y).trans
    (markedRealizationAdjunctionEquiv v adj (e.app ⦋0⦌)
      (rightMappingWeightSource.app d) (rightMappingWeightTarget.app d) x y)).trans
    (rightMappingCoherentFunctorEquiv v e h d.len _ _)

/-- The prescribed transpose acts by the composite of the three equivalences. -/
theorem nerveRightMappingSimplexEquiv_apply {d : SimplexCategory}
    (a : (rightMappingSpace x y).obj (op d)) :
    nerveRightMappingSimplexEquiv v adj e h x y d a =
      rightMappingSingularSimplexEquiv v _ d
        ((rightMappingComparisonTranspose v x y
          ((adj.counit.app C).map (vertex R v x) (vertex R v y))).app (op d) a) := by
  have ha := rightMappingComparisonTranspose_nerve_app v adj x y (SSet.yonedaEquiv.symm a)
  rw [Equiv.apply_symm_apply] at ha
  exact ha.symm

include e h in
/-- The transpose of the postcomposed comparison is invertible without fibrancy. -/
theorem isIso_rightMappingComparisonTranspose_nerve :
    IsIso (rightMappingComparisonTranspose v x y
      ((adj.counit.app C).map (vertex R v x) (vertex R v y))) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  rintro ⟨d⟩
  apply (CategoryTheory.isIso_iff_bijective _).2
  let E := (nerveRightMappingSimplexEquiv v adj e h x y d).trans
    (rightMappingSingularSimplexEquiv v _ d).symm
  refine Eq.mp (congrArg (@Function.Bijective _ _) (funext ?_)) E.bijective
  intro a
  dsimp only [E, Equiv.trans_apply]
  rw [nerveRightMappingSimplexEquiv_apply,
    Equiv.symm_apply_apply]

/-- Right mapping spaces of a nerve are Q-singular complexes on the corresponding Homs. -/
def nerveRightMappingIso :
    rightMappingSpace x y ≅ (rightMappingSingular v).obj
      ((adj.counit.app C).obj (vertex R v x) ⟶[SSet.{u}] (adj.counit.app C).obj (vertex R v y)) :=
  letI := isIso_rightMappingComparisonTranspose_nerve v adj e h x y
  asIso (rightMappingComparisonTranspose v x y
    ((adj.counit.app C).map (vertex R v x) (vertex R v y)))

/-- The forward map is the transpose against the actual enriched counit. -/
theorem nerveRightMappingIso_hom :
    (nerveRightMappingIso v adj e h x y).hom = rightMappingComparisonTranspose v x y
      ((adj.counit.app C).map (vertex R v x) (vertex R v y)) := rfl

/-- Naturality in enriched functors, transporting both object labels. -/
theorem nerveRightMappingIso_naturality (F : C ⟶ D) :
    rightMappingSpaceMap (N.map F) x y ≫
      (nerveRightMappingIso v adj e h ((N.map F).app (op ⦋0⦌) x)
        ((N.map F).app (op ⦋0⦌) y)).hom =
    (nerveRightMappingIso v adj e h x y).hom ≫ (rightMappingSingular v).map
      (homMap F (simplicialAdjunctionVertexEquiv_naturality v adj (e.app ⦋0⦌) F x).symm
        (simplicialAdjunctionVertexEquiv_naturality v adj (e.app ⦋0⦌) F y).symm) := by
  rw [nerveRightMappingIso_hom, nerveRightMappingIso_hom, rightMappingComparisonTranspose,
    rightMappingComparisonTranspose, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_right, rightMappingComparison_naturality_assoc,
    Category.assoc]
  have hx := (simplicialAdjunctionVertexEquiv_naturality v adj (e.app ⦋0⦌) F x).symm
  have hy := (simplicialAdjunctionVertexEquiv_naturality v adj (e.app ⦋0⦌) F y).symm
  have hl := homMap_comp (F := R.map (N.map F)) (G := adj.counit.app D)
    (H := adj.counit.app C ≫ F) (adj.counit.naturality F)
    (vertex_map R v (N.map F) x) (vertex_map R v (N.map F) y) rfl rfl hx hy
  have hr := homMap_comp (F := adj.counit.app C) (G := F)
    (H := adj.counit.app C ≫ F) rfl rfl rfl hx hy hx hy
  apply congrArg
  apply congrArg
  simpa only [realizedHomMap, homMap, eqToHom_refl, Category.comp_id] using hl.trans hr.symm

/-- The named-objects version, using the inverse of the vertex bijection. -/
def nerveRightMappingIsoOfObjects (X Y : C) :
    rightMappingSpace ((simplicialAdjunctionVertexEquiv v adj (e.app ⦋0⦌) C).symm X)
      ((simplicialAdjunctionVertexEquiv v adj (e.app ⦋0⦌) C).symm Y) ≅
      (rightMappingSingular v).obj (X ⟶[SSet.{u}] Y) := by
  let E := simplicialAdjunctionVertexEquiv v adj (e.app ⦋0⦌) C
  exact nerveRightMappingIso v adj e h (E.symm X) (E.symm Y) ≪≫
    (rightMappingSingular v).mapIso (eqToIso (by
      change (E (E.symm X) ⟶[SSet.{u}] E (E.symm Y)) = _
      rw [E.apply_symm_apply, E.apply_symm_apply]))

include e h in
/-- For a Kan enriched Hom, Kan replacement inverts the comparison followed by
the enriched counit. This only concerns the composite. -/
theorem isIso_map_rightMappingComparison_counit
    [((adj.counit.app C).obj (vertex R v x) ⟶[SSet.{u}]
      (adj.counit.app C).obj (vertex R v y)).KanComplex] :
    IsIso (toKanHomotopyCategory.map (rightMappingComparison R v x y ≫
      (adj.counit.app C).map (vertex R v x) (vertex R v y))) := by
  rw [← isIso_map_rightMappingComparisonTranspose_iff v e h]
  let := isIso_rightMappingComparisonTranspose_nerve v adj e h x y
  infer_instance

end
end LeanFormalizations.Quasicategories
