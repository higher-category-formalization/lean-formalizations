module

public import LeanFormalizations.Quasicategories.KanProjectionCounit

/-!
# Transposing the right mapping comparison

For the Q-adjunction, evaluate transposes on all simplices. On the nerve of a
simplicial category C, postcompose the comparison by the realization counit
and transpose. On a marked simplex Jⁿ → N(C) the resulting singular simplex
is the map on forward Homs of its adjoint R(Jⁿ) → C.

This gives the forward map in [HTT Proposition 2.2.2.13](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L388-L404)
at the actual images of the marked vertices. The bijectivity of this map and
the [general comparison](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L819-L853)
remain separate.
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
  (e : SSet.stdSimplex ⋙ R ≅ ordinals) (h : Preserves R)
  {P X Z : SSet.{u}} {d : SimplexCategory}

/-- The transpose of a map out of Q-realization evaluates on each weight generator. -/
theorem rightMappingAdjunction_homEquiv_app
    (f : (rightMappingRealization R v).obj P ⟶ Z) (a : P.obj (op d)) :
    rightMappingSingularSimplexEquiv v Z d
        (((rightMappingAdjunction v).homEquiv P Z f).app (op d) a) =
      (rightMappingRealizationStdSimplexIso R v).inv.app d ≫
        (rightMappingRealization R v).map (SSet.yonedaEquiv.symm a) ≫ f :=
  congrArg ULift.down (CompleteSegalSpaces.simplicialWeightsYonedaAdjunction_homEquiv_app
    (rightMappingCoherentWeight R v) (P := P) f a)

/-- The Q-counit evaluates the singular simplex indexing the generator. -/
theorem rightMappingAdjunction_counit_generator
    (a : ((rightMappingSingular v).obj Z).obj (op d)) :
    (rightMappingRealizationStdSimplexIso R v).inv.app d ≫
        (rightMappingRealization R v).map (SSet.yonedaEquiv.symm a) ≫
          (rightMappingAdjunction v).counit.app Z =
      rightMappingSingularSimplexEquiv v Z d a := by
  rw [← rightMappingAdjunction_homEquiv_app (Z := Z)]
  rw [← (rightMappingAdjunction v).homEquiv_symm_id Z, Equiv.apply_symm_apply]
  rfl

/-- The mate sends every simplex to its precomposition with the maximum on Q. -/
theorem rightMappingRealizationProjection_mate_app (a : X.obj (op d)) :
    rightMappingSingularSimplexEquiv v X d
        (((projectionMate (rightMappingAdjunction v)
          (rightMappingRealizationProjection v e h)).app X).app (op d) a) =
      (rightMappingCoherentWeightProjection v e h).app d ≫ SSet.yonedaEquiv.symm a :=
  (rightMappingAdjunction_homEquiv_app v ((rightMappingRealizationProjection v e h).app X) a).trans
    (rightMappingRealizationProjection_generator v e h _)

/-- Every map from Q-realization factors by realizing its transpose and then evaluating. -/
theorem rightMappingAdjunction_map_homEquiv_counit
    (f : (rightMappingRealization R v).obj P ⟶ Z) :
    (rightMappingRealization R v).map ((rightMappingAdjunction v).homEquiv P Z f) ≫
      (rightMappingAdjunction v).counit.app Z = f := by
  erw [← Adjunction.homEquiv_symm_apply, Equiv.symm_apply_apply]

include e h in
/-- For Kan targets, Kan replacement inverts a transpose exactly when it inverts
the original map. No condition on the source is needed. -/
theorem isIso_map_rightMappingAdjunction_homEquiv_iff [Z.KanComplex]
    (f : (rightMappingRealization R v).obj P ⟶ Z) :
    IsIso (toKanHomotopyCategory.map ((rightMappingAdjunction v).homEquiv P Z f)) ↔
      IsIso (toKanHomotopyCategory.map f) := by
  have := isIso_map_rightMappingRealizationCounit v e h Z
  rw [← isIso_map_rightMappingRealization_iff v e h,
    ← isIso_comp_right_iff _ (toKanHomotopyCategory.map ((rightMappingAdjunction v).counit.app Z)),
    ← Functor.map_comp, rightMappingAdjunction_map_homEquiv_counit]

/-- Transpose the comparison after mapping the realized Hom into a target Z. -/
def rightMappingComparisonTranspose (x y : X _⦋0⦌) (f : realizedHom R v x y ⟶ Z) :
    rightMappingSpace x y ⟶ (rightMappingSingular v).obj Z :=
  (rightMappingAdjunction v).homEquiv _ _ (rightMappingComparison R v x y ≫ f)

/-- Each simplex acts by realizing its marked map, taking the forward enriched Hom
and postcomposing by f. -/
theorem rightMappingComparisonTranspose_app (x y : X _⦋0⦌) (f : realizedHom R v x y ⟶ Z)
    (a : (rightMappingSpace x y).obj (op d)) :
    rightMappingSingularSimplexEquiv v Z d
        ((rightMappingComparisonTranspose v x y f).app (op d) a) =
      rightMappingComparisonSimplex R v x y (SSet.yonedaEquiv.symm a) ≫ f := by
  rw [rightMappingComparisonTranspose, rightMappingAdjunction_homEquiv_app]
  exact rightMappingComparison_ι_assoc R v x y _ f

/-- Factor the postcomposed comparison through the actual Q-counit. -/
theorem rightMappingComparisonTranspose_counit (x y : X _⦋0⦌) (f : realizedHom R v x y ⟶ Z) :
    (rightMappingRealization R v).map (rightMappingComparisonTranspose v x y f) ≫
      (rightMappingAdjunction v).counit.app Z = rightMappingComparison R v x y ≫ f :=
  rightMappingAdjunction_map_homEquiv_counit v _

include e h in
/-- For a Kan target, inversion of the composite reduces to inversion of its transpose. -/
theorem isIso_map_rightMappingComparisonTranspose_iff [Z.KanComplex]
    (x y : X _⦋0⦌) (f : realizedHom R v x y ⟶ Z) :
    IsIso (toKanHomotopyCategory.map (rightMappingComparisonTranspose v x y f)) ↔
      IsIso (toKanHomotopyCategory.map (rightMappingComparison R v x y ≫ f)) :=
  isIso_map_rightMappingAdjunction_homEquiv_iff v e h _

variable {N : SCat.{u} ⥤ SSet.{u}} (adj : R ⊣ N) {C : SCat.{u}}

/-- Evaluate the enriched adjoint of a marked simplex on one marked vertex. -/
theorem rightMappingAdjoint_vertex (g : P ⟶ N.obj C)
    {a : P _⦋0⦌} {x : (N.obj C) _⦋0⦌} (ha : g.app (op ⦋0⦌) a = x) :
    ((adj.homEquiv P C).symm g).obj (vertex R v a) =
      (adj.counit.app C).obj (vertex R v x) := by
  rw [adj.homEquiv_symm_apply]
  change (adj.counit.app C).obj ((R.map g).obj (vertex R v a)) = _
  rw [vertex_map, ha]

/-- On N(C), postcompose with the enriched counit. The resulting singular simplex
is the forward Hom map of the adjoint of the marked map from J. Both endpoints
are evaluated by the counit. No fibrancy or bijectivity hypothesis is used. -/
theorem rightMappingComparisonTranspose_nerve_app (x y : (N.obj C) _⦋0⦌)
    (a : SSet.stdSimplex.obj d ⟶ rightMappingSpace x y) :
    rightMappingSingularSimplexEquiv v _ d
        ((rightMappingComparisonTranspose v x y
          ((adj.counit.app C).map (vertex R v x) (vertex R v y))).app (op d)
          (SSet.yonedaEquiv a)) =
      homMap ((adj.homEquiv (rightMappingWeight.obj d) C).symm (rightMappingMarkedMap x y a))
        (rightMappingAdjoint_vertex v adj _ (rightMappingMarkedMap_source x y a))
        (rightMappingAdjoint_vertex v adj _ (rightMappingMarkedMap_target x y a)) := by
  rw [rightMappingComparisonTranspose_app, Equiv.symm_apply_apply]
  unfold rightMappingComparisonSimplex realizedHomMap
  refine (congrArg (fun k ↦ _ ≫ k) (Category.comp_id _).symm).trans ?_
  exact homMap_comp (adj.homEquiv_symm_apply _ _ (rightMappingMarkedMap x y a)).symm
    _ _ rfl rfl _ _

end
end LeanFormalizations.Quasicategories
