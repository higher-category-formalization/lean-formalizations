module

public import LeanFormalizations.Quasicategories.EdgeTransport
public import LeanFormalizations.Quasicategories.SimplicialMappingPathComparison
public import LeanFormalizations.Quasicategories.KanPullbackCospans
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
-- Use the existing two-endpoint assembly and the Kan tensor lemma locally.
import all LeanFormalizations.Quasicategories.SimplicialMappingPathComparison
import all LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.Quasicategories.Cofinality
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# The actual covariant uniqueness map with prescribed endpoints

[Rzk §8, RS17 Lemma 8.15](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/simplicial-hott/08-covariant.rzk.md#L1353-L1438)
uses the target projection of a contraction from the chosen transport lift
to the given lift. Work with the strict section space over the edge, keeping
the source and the target as parameters in both the domain and codomain.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra MorphismProperty
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial SSet.modelCategoryQuillen
universe u

namespace LeanFormalizations.Quasicategories.CovariantUniqueness

open SSet SimplicialMappingPath
noncomputable section

variable {E B U V A K : SSet.{u}}


/-- Joint evaluation with the source first, then the target. -/
public abbrev atEnds (l : A ⟶ U) (r : A ⟶ V) := lift l r

-- Identify joint evaluation as the base change of restriction to the two
-- discrete endpoints. Separate fibrancy of the projections would not suffice.
private theorem joint (p : E ⟶ B) (hp : leftFibrations p) (e : Δ[1] ⟶ B) :
    Fibration (atEnds (edgeSectionEvaluation p e 1) (edgeSectionEvaluation p e 0)) := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom endpointInclusion p
  obtain ⟨_, _, _, h⟩ := isPullback_sectionSpaceRestriction endpointInclusion p e q
  let : KanComplex (sectionSpace p (endpointInclusion ≫ e)) := kanComplex_sectionSpace_left hp _
  have hR := fibration_of_leftFibrations_of_kanComplex _
    (leftFibrations.of_isPullback h (leftFibrations_internalHomComparison hp q))
  let R := sectionSpaceRestriction endpointInclusion p e
  let L := sectionSpace p e
  let U := pullback p (stdSimplex.δ (1 : Fin 2) ≫ e)
  let V := pullback p (stdSimplex.δ (0 : Fin 2) ≫ e)
  let d := endpointInclusion ≫ e
  let b := endpointFamily (fst U V ≫ pullback.fst p (stdSimplex.δ 1 ≫ e))
    (snd U V ≫ pullback.fst p (stdSimplex.δ 0 ≫ e))
  have hb : b ≫ p = fst endpointPair (U ⊗ V) ≫ d := by
    apply discreteEndpoint_hom_ext
    · rw [← Category.assoc, endpointFamily_false, Category.assoc, pullback.condition]
      simp [d, discreteEndpoint, stdSimplex.δ_one_eq_const]
      rfl
    · rw [← Category.assoc, endpointFamily_true, Category.assoc, pullback.condition]
      simp [d, discreteEndpoint, stdSimplex.δ_zero_eq_const]
      rfl
  let m := (sectionSpaceHomEquiv p d (U ⊗ V)).symm ⟨b, hb⟩
  have em : ∀ {T : SSet.{u}} (z : T ⟶ U ⊗ V),
      (sectionSpaceHomEquiv p d T (z ≫ m)).val = endpointPair ◁ z ≫ b := by
    intro T z
    dsimp only [m]
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
  let j := atEnds (edgeSectionEvaluation p e 1) (edgeSectionEvaluation p e 0)
  have compatibility {T : SSet.{u}} (z : T ⟶ L) (f : T ⟶ U ⊗ V) :
      z ≫ R = f ≫ m ↔ z ≫ j = f := by
    rw [← (sectionSpaceHomEquiv p d T).injective.eq_iff, Subtype.ext_iff,
      em, sectionSpaceHomEquiv_comp_restriction]
    have along (i : Fin 2) :
        leftCylinderEndpoint (if i = 1 then 0 else 1) T ≫
          (sectionSpaceHomEquiv p e T z).val =
        z ≫ edgeSectionEvaluation p e i ≫ pullback.fst p (stdSimplex.δ i ≫ e) := by
      rw [edgeSectionEvaluation_fst_eq_family]
      rw [← Category.assoc]
      congr 1
      fin_cases i <;> apply CartesianMonoidalCategory.hom_ext <;>
        simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const]
    have step (c : Bool) :
        discreteEndpoint c T ≫ endpointPair ◁ f = f ≫ discreteEndpoint c (U ⊗ V) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [discreteEndpoint]
    constructor
    · intro he
      apply CartesianMonoidalCategory.hom_ext
      · apply pullback.hom_ext
        · have h₀ := congrArg (discreteEndpoint false T ≫ ·) he
          rw [← Category.assoc, discreteEndpoint_whisker_endpointInclusion,
            ← Category.assoc, step, Category.assoc, endpointFamily_false] at h₀
          dsimp only [j, atEnds]
          simp only [Category.assoc, CartesianMonoidalCategory.lift_fst_assoc]
          exact (along 1).symm.trans h₀
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · apply pullback.hom_ext
        · have h₁ := congrArg (discreteEndpoint true T ≫ ·) he
          rw [← Category.assoc, discreteEndpoint_whisker_endpointInclusion,
            ← Category.assoc, step, Category.assoc, endpointFamily_true] at h₁
          dsimp only [j, atEnds]
          simp only [Category.assoc, CartesianMonoidalCategory.lift_snd_assoc]
          exact (along 0).symm.trans h₁
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rintro rfl
      dsimp only [j, atEnds]
      apply discreteEndpoint_hom_ext
      · rw [← Category.assoc, discreteEndpoint_whisker_endpointInclusion, ← Category.assoc,
          step, Category.assoc, endpointFamily_false, Category.assoc,
          CartesianMonoidalCategory.lift_fst_assoc]
        exact along 1
      · rw [← Category.assoc, discreteEndpoint_whisker_endpointInclusion, ← Category.assoc,
          step, Category.assoc, endpointFamily_true, Category.assoc,
          CartesianMonoidalCategory.lift_snd_assoc]
        exact along 0
  have pb : IsPullback (𝟙 L) j R m := by
    apply IsPullback.mk'
    · exact (compatibility (𝟙 L) j).2 (Category.id_comp _)
    · intro T x y hxy _
      simpa only [Category.comp_id] using hxy
    · intro T z a hz
      exact ⟨z, Category.comp_id _, (compatibility z a).1 hz⟩
  exact (SSet.modelCategoryQuillen.fibration_iff _).mpr
    (SSet.modelCategoryQuillen.J.rlp.of_isPullback pb
      ((SSet.modelCategoryQuillen.fibration_iff _).mp hR))


/-- For a transport f, retain the input as well as the far endpoint
of the path out of its image. -/
public abbrev based (f : U ⟶ V) := atEnds (source f) (target f)

private theorem based_fibration (f : U ⟶ V) [V.KanComplex] : Fibration (based f) := by
  let leg := lift (fst U V ≫ f) (snd U V)
  have pb : IsPullback (path f) (based f) (arrowEndpoints V) leg := by
    apply IsPullback.mk'
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [leg]
        simp only [Category.assoc, arrowEndpoints, based, atEnds, source,
          CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst_assoc, path,
          pullback.condition]
      · simp [arrowEndpoints, leg, based, atEnds, target]
    · intro T x y h₁ h₂
      apply pullback.hom_ext
      · exact h₁
      · simpa only [Category.assoc, based, atEnds, CartesianMonoidalCategory.lift_fst]
          using congrArg (· ≫ fst U V) h₂
    · intro T a b he
      have hm : a ≫ arrowEndpoint V 0 = (b ≫ fst U V) ≫ f := by
        simpa only [Category.assoc, arrowEndpoints, leg, CartesianMonoidalCategory.lift_fst]
          using congrArg (· ≫ fst V V) he
      refine ⟨pullback.lift a (b ≫ fst U V) hm, pullback.lift_fst .., ?_⟩
      apply CartesianMonoidalCategory.hom_ext
      · simp [based, atEnds, source]
      · have hx := congrArg (· ≫ snd V V) he
        simpa only [Category.assoc, based, atEnds, target, path, arrowEndpoints, leg,
          CartesianMonoidalCategory.lift_snd, pullback.lift_fst_assoc] using hx
  exact (SSet.modelCategoryQuillen.fibration_iff _).mpr
    (SSet.modelCategoryQuillen.J.rlp.of_isPullback pb
      ((SSet.modelCategoryQuillen.fibration_iff _).mp (fibration_arrowEndpoints V)))

private theorem based_source (f : U ⟶ V) [V.KanComplex] :
    (monomorphisms SSet.{u}).rlp (source f) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback (arrowEndpoint V 0) f)
    (rlp_monomorphisms_sourceEndpoint V)

/-- The section and the chosen contraction of the *whole* lift, parameterized
by the source fiber. The source does not move during this contraction. -/
public structure Choice (l : A ⟶ U) where
  center : U ⟶ A
  section_eq : center ≫ l = 𝟙 _
  contractLift : (Δ[1] : SSet.{u}) ⊗ A ⟶ A
  start : leftCylinderEndpoint 0 A ≫ contractLift = l ≫ center
  finish : leftCylinderEndpoint 1 A ≫ contractLift = 𝟙 _
  fixed : contractLift ≫ l = snd _ A ≫ l

private theorem fibration_of_trivial {l : A ⟶ U} (hl : (monomorphisms SSet.{u}).rlp l) :
    Fibration l :=
  (SSet.modelCategoryQuillen.fibration_iff _).mpr fun _ _ i hi ↦
    hl _ (SSet.modelCategoryQuillen.J_le_monomorphisms i hi)

private theorem choose {l : A ⟶ U} (hl : (monomorphisms SSet.{u}).rlp l)
    (s : U ⟶ A) (hs : s ≫ l = 𝟙 U) : ∃ c : Choice l, c.center = s := by
  obtain ⟨H, h₀, h₁, hb⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hl
    (show (l ≫ s) ≫ l = l by rw [Category.assoc, hs, Category.comp_id])
    (Category.id_comp l)
  let k : (Δ[1] : SSet.{u}) ⟶ coherentIso := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let i := lift (snd (Δ[1] : SSet.{u}) A) (fst _ A ≫ k)
  refine ⟨⟨s, hs, i ≫ H, ?_, ?_, ?_⟩, rfl⟩
  · rw [← Category.assoc, ← h₀]
    rfl
  · rw [← Category.assoc, ← h₁]
    rfl
  · rw [Category.assoc, hb, CartesianMonoidalCategory.lift_fst_assoc]

namespace Choice

variable {l : A ⟶ U} (c : Choice l) (r : A ⟶ V)

/-- The selected target of transport, including all simplicial parameters. -/
public abbrev transport := c.center ≫ r

/-- Apply target evaluation to the entire chosen lift contraction. -/
@[expose] public def projected : A ⟶ paths V := curry (c.contractLift ≫ r)

/-- The projected path runs from the chosen transport. -/
public theorem projected_start :
    c.projected r ≫ arrowEndpoint V 0 = l ≫ c.transport r := by
  rw [projected, curry_arrowEndpoint, ← Category.assoc, c.start, Category.assoc]

/-- The projected path ends at the target of the original lift. -/
public theorem projected_finish : c.projected r ≫ arrowEndpoint V 1 = r := by
  rw [projected, curry_arrowEndpoint, ← Category.assoc, c.finish, Category.id_comp]

/-- The total map from lifts to paths with the chosen source. -/
@[expose] public def total : A ⟶ obj (c.transport r) :=
  pullback.lift (c.projected r) l (c.projected_start r)

/-- Both strict projections of the total map. -/
public theorem total_ends :
    c.total r ≫ based (c.transport r) = atEnds l r := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [total, atEnds, based, source]
  · simp [total, atEnds, based, target, path, c.projected_finish]

/-- After projecting the total comparison, the specified path is retained
on all parameter simplices. -/
@[reassoc] public theorem total_path :
    c.total r ≫ path (c.transport r) = c.projected r :=
  pullback.lift_fst ..

/-- Total-space part of the argument. Both projections to U are trivial
Kan fibrations and this particular comparison commutes with them. -/
public theorem total_inverse [U.KanComplex] [V.KanComplex] (hl : (monomorphisms SSet.{u}).rlp l) :
    HasSimplicialHomotopyInverse (c.total r) := by
  have ht := based_source (c.transport r)
  have he : categoricalEquivalences (c.total r) := by
    apply categoricalEquivalences.of_postcomp _ _ (categoricalEquivalence_of_rlp_monomorphisms ht)
    rw [total, source, pullback.lift_snd]
    exact categoricalEquivalence_of_rlp_monomorphisms hl
  let : Fibration l := fibration_of_trivial hl
  let : Fibration (source (c.transport r)) := fibration_of_trivial ht
  let : KanComplex A := isFibrant_of_fibration l
  let : KanComplex (obj (c.transport r)) := isFibrant_of_fibration (source (c.transport r))
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mp he

/-- The strict source coordinate of the specified map recovers the original
source. Pullback along a point therefore fixes u before summing over v. -/
public theorem total_source :
    c.total r ≫ source (c.transport r) = l :=
  pullback.lift_snd ..

/-- The total-map assertion of Lemma 8.15 over a prescribed family of
sources. The target and the lift vary together. -/
public theorem total_over [U.KanComplex] [V.KanComplex] [K.KanComplex]
    (hl : (monomorphisms SSet.{u}).rlp l) (u : K ⟶ U) :
    HasSimplicialHomotopyInverse (kanPullbackMapOver (c.total r) (c.total_source r) u) := by
  let q := source (c.transport r)
  have hq := based_source (c.transport r)
  let : Fibration l := fibration_of_trivial hl
  let : Fibration q := fibration_of_trivial hq
  let : KanComplex A := isFibrant_of_fibration l
  let : KanComplex (obj (c.transport r)) := isFibrant_of_fibration q
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations
    (c.total r) (c.total_source r) u (c.total_inverse r hl)

end Choice

/-- For any prescribed section of source evaluation there is a contraction relative
to that evaluation, with the indicated orientation. -/
public theorem exists_choice (p : E ⟶ B) (hp : leftFibrations p) (e : Δ[1] ⟶ B) :
    ∀ (s : pullback p (stdSimplex.δ (1 : Fin 2) ≫ e) ⟶ sectionSpace p e),
      s ≫ edgeSectionEvaluation p e 1 = 𝟙 _ →
        ∃ c : Choice (edgeSectionEvaluation p e 1), c.center = s :=
  choose (rlp_monomorphisms_edgeSectionEvaluation_source p hp e)

/-- Realize curried covariant uniqueness. At a lift with source u and target v,
the corresponding path from transport(u) to v is exactly the projection of
the supplied contraction. Both endpoints may vary over the Kan family K. -/
public theorem fiberwise (p : E ⟶ B) (hp : leftFibrations p) (e : Δ[1] ⟶ B)
    (c : Choice (edgeSectionEvaluation p e 1)) [K.KanComplex]
    (u : K ⟶ pullback p (stdSimplex.δ (1 : Fin 2) ≫ e))
    (v : K ⟶ pullback p (stdSimplex.δ (0 : Fin 2) ≫ e)) :
    HasSimplicialHomotopyInverse (kanPullbackMapOver (c.total (edgeSectionEvaluation p e 0))
      (c.total_ends (edgeSectionEvaluation p e 0)) (lift u v)) := by
  let S := pullback p (stdSimplex.δ (1 : Fin 2) ≫ e)
  let T := pullback p (stdSimplex.δ (0 : Fin 2) ≫ e)
  let l := edgeSectionEvaluation p e 1
  let r := edgeSectionEvaluation p e 0
  have hl := rlp_monomorphisms_edgeSectionEvaluation_source p hp e
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  let : KanComplex S := kanComplex_pullback_of_leftFibrations p hp _
  let : KanComplex T := kanComplex_pullback_of_leftFibrations p hp _
  let : KanComplex (S ⊗ T) := kanComplex_tensor S T
  let : Fibration (atEnds l r) := joint p hp e
  let : Fibration (based (c.transport r)) := based_fibration (c.transport r)
  let : KanComplex (sectionSpace p e) := kanComplex_sectionSpace_left hp e
  let : KanComplex (obj (c.transport r)) := isFibrant_of_fibration (based (c.transport r))
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations (c.total r)
    (c.total_ends r) (lift u v) (c.total_inverse r hl)

/-- The endpoint-fixed comparison on an arbitrary family of specified inputs.
The first projection retains the chosen path, the second the parameter. -/
public theorem comparison_fst {l : A ⟶ U} (c : Choice l) (r : A ⟶ V)
    (u : K ⟶ U) (v : K ⟶ V) :
    kanPullbackMapOver (c.total r) (c.total_ends r) (lift u v) ≫
      pullback.fst (based (c.transport r)) (lift u v) ≫ path (c.transport r) =
    pullback.fst (atEnds l r) (lift u v) ≫ c.projected r := by
  rw [kanPullbackMapOver, pullback.lift_fst_assoc, Category.assoc, c.total_path]

/-- The strict comparison preserves the parameter of the prescribed endpoints. -/
public theorem comparison_snd {l : A ⟶ U} (c : Choice l) (r : A ⟶ V)
    (u : K ⟶ U) (v : K ⟶ V) :
    kanPullbackMapOver (c.total r) (c.total_ends r) (lift u v) ≫
      pullback.snd (based (c.transport r)) (lift u v) =
    pullback.snd (atEnds l r) (lift u v) :=
  pullback.lift_snd ..

end
end LeanFormalizations.Quasicategories.CovariantUniqueness
