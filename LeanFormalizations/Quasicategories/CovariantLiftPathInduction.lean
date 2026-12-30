module

public import LeanFormalizations.Quasicategories.SimplicialMappingPathComparison
import all LeanFormalizations.Quasicategories.SimplicialMappingPathComparison
public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Computing first-path-Σ on a covariant lift contraction

In rzk-shott, §8 uses first-path-Σ from 06-sigma, which calls the ind-path
definition of ap from 01-paths. We interpret this instance of induction by
extension from the constant paths in the strict lift space. All choices of
extension compare with projection, relative to reflexivity and both endpoints.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen
universe u

namespace LeanFormalizations.Quasicategories.LiftPathInduction
open SimplicialMappingPath
noncomputable section

variable {X Y : SSet.{u}} (r : X ⟶ Y)

/-- The two endpoint constraints in the motive of ap. -/
def motive : paths X ⟶ Y ⊗ Y :=
  CartesianMonoidalCategory.lift (arrowEndpoint X 0 ≫ r) (arrowEndpoint X 1 ≫ r)

/-- A simplicial filler of the path induction problem defining ap.
The top side is the value at reflexivity, the bottom side prescribes both endpoints. -/
structure Action where
  term : paths X ⟶ paths Y
  compute : constantPath X ≫ term = r ≫ constantPath Y
  endpoints : term ≫ arrowEndpoints Y = motive r

/-- The induction problem allows extension into any fibrant motive over the path object. -/
theorem reflexivity_anodyne (X : SSet.{u}) [X.KanComplex] :
    anodyneExtensions (constantPath X) := by
  have w := constantPath_endpoint X 0
  have : Mono (constantPath X) := mono_of_mono_fac w
  apply anodyneExtensions_of_mono_of_isIso_toKanHomotopyCategory_map
  have h : IsIso (toKanHomotopyCategory.map (arrowEndpoint X 0)) :=
    isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      (categoricalEquivalence_of_rlp_monomorphisms (rlp_monomorphisms_sourceEndpoint X))
  have : IsIso (toKanHomotopyCategory.map (constantPath X) ≫
      toKanHomotopyCategory.map (arrowEndpoint X 0)) := by
    rw [← Functor.map_comp, w, CategoryTheory.Functor.map_id]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (arrowEndpoint X 0))

/-- Construct an action using only the computation rule and path induction. -/
theorem exists_action [X.KanComplex] [Y.KanComplex] : Nonempty (Action r) := by
  have : Fibration (arrowEndpoints Y) := fibration_arrowEndpoints Y
  have h := reflexivity_anodyne X
  rw [anodyneExtensions_eq_llp_rlp] at h
  have : HasLiftingProperty (constantPath X) (arrowEndpoints Y) :=
    h _ ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance)
  have sq : CommSq (r ≫ constantPath Y) (constantPath X) (arrowEndpoints Y) (motive r) := by
    constructor
    apply CartesianMonoidalCategory.hom_ext <;> simp [motive, arrowEndpoints]
  exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩

/-- The strict pointwise action also has the endpoint and reflexivity equations. -/
def projection : Action r where
  term := (ihom Δ[1]).map r
  compute := constantPath_naturality r
  endpoints := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [arrowEndpoints, motive, Category.assoc, lift_fst, lift_snd, arrowEndpoint_postcomp]

variable {r}

/-- A path between actions through paths with fixed ends, constant on reflexivity. -/
theorem compare [X.KanComplex] [Y.KanComplex] (a : Action r) :
    ∃ H : paths X ⟶ paths (paths Y),
      H ≫ arrowEndpoint _ 0 = a.term ∧ H ≫ arrowEndpoint _ 1 = (ihom Δ[1]).map r ∧
      H ≫ (ihom Δ[1]).map (arrowEndpoints Y) = motive r ≫ constantPath _ ∧
      constantPath X ≫ H = r ≫ constantPath Y ≫ constantPath (paths Y) := by
  have : Fibration (arrowEndpoints Y) := fibration_arrowEndpoints Y
  obtain ⟨H, hr, hb, h₀, h₁⟩ := exists_bothPathLift (constantPath X) (reflexivity_anodyne X)
    (arrowEndpoints Y) (r ≫ constantPath Y ≫ constantPath (paths Y))
    (motive r ≫ constantPath _) a.term (projection r).term
    (by rw [Category.assoc, Category.assoc, constantPath_endpoint, Category.comp_id, a.compute])
    (by rw [Category.assoc, Category.assoc, constantPath_endpoint, Category.comp_id, (projection r).compute])
    (by rw [Category.assoc, Category.assoc, constantPath_naturality, ← a.endpoints,
        ← Category.assoc (constantPath X), ← Category.assoc (constantPath X), a.compute,
        Category.assoc, Category.assoc])
    (by rw [Category.assoc, constantPath_endpoint, Category.comp_id, a.endpoints])
    (by rw [Category.assoc, constantPath_endpoint, Category.comp_id, (projection r).endpoints])
  exact ⟨H, h₀, h₁, hb, hr⟩

variable {E B : SSet.{u}} (p : E ⟶ B) (f : Δ[1] ⟶ B)

/-- The two actual fibers are over the distinct cofaces of the given edge. -/
abbrev Value (i : Fin 2) := pullback p (stdSimplex.δ i ≫ f)

variable (u₀ : Δ[0] ⟶ Value p f 1)

/-- The analytic dependent sum of the endpoints and lifts with prescribed input. -/
abbrev Lifts := pullback (edgeSectionEvaluation p f 1) u₀

/-- First projection of that sum, evaluation at the other end of the lift. -/
def first : Lifts p f u₀ ⟶ Value p f 0 :=
  pullback.fst (edgeSectionEvaluation p f 1) u₀ ≫ edgeSectionEvaluation p f 0

private theorem lifts_trivial (hp : leftFibrations p) :
    (monomorphisms SSet.{u}).rlp (pullback.snd (edgeSectionEvaluation p f 1) u₀) :=
  (monomorphisms _).rlp.of_isPullback (IsPullback.of_hasPullback _ _)
    (rlp_monomorphisms_edgeSectionEvaluation_source p hp f)

theorem lifts_kan (hp : leftFibrations p) : KanComplex (Lifts p f u₀) := by
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  let q := pullback.snd (edgeSectionEvaluation p f 1) u₀
  have hl : leftFibrations q := by
    rintro _ _ _ ⟨i, _⟩
    exact lifts_trivial p f u₀ hp _ (show Mono _ by infer_instance)
  have : Fibration q := fibration_of_leftFibrations_of_kanComplex q hl
  exact isFibrant_of_fibration q

/-- In particular, a choice by path elimination exists on the strict lift object. -/
theorem lift_action (hp : leftFibrations p) : Nonempty (Action (first p f u₀)) := by
  have := lifts_kan p f u₀ hp
  have : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  have := kanComplex_pullback_of_leftFibrations p hp (stdSimplex.δ (0 : Fin 2) ≫ f)
  exact exists_action _

/-- A witness of covariance for this input. No normalization of the contraction
at its own center is imposed. -/
structure Contraction where
  center : Δ[0] ⟶ Lifts p f u₀
  shrink : Lifts p f u₀ ⟶ paths (Lifts p f u₀)
  start : shrink ≫ arrowEndpoint _ 0 = pullback.snd (edgeSectionEvaluation p f 1) u₀ ≫ center
  finish : shrink ≫ arrowEndpoint _ 1 = 𝟙 _

/-- Construct the witness directly from source lifting. -/
theorem exists_contraction (hp : leftFibrations p) : Nonempty (Contraction p f u₀) := by
  let L := Lifts p f u₀
  let q := pullback.snd (edgeSectionEvaluation p f 1) u₀
  have h := lifts_trivial p f u₀ hp
  obtain ⟨s, _, hs, _⟩ := exists_coherentSection_of_rlp_monomorphisms h
  obtain ⟨H, h₀, h₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms h
    (show (q ≫ s) ≫ q = q by rw [Category.assoc, hs, Category.comp_id]) (Category.id_comp q)
  let e : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := yonedaEquiv.symm coherentIso.hom.edge
  refine ⟨⟨s, MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) L).hom ≫ L ◁ e ≫ H), ?_, ?_⟩⟩
  · rw [curry_arrowEndpoint, ← ι₀_braiding_eq_leftCylinderEndpoint,
      Category.assoc, SymmetricCategory.symmetry_assoc, ← h₀, ← Category.assoc]
    congr 1
  · rw [curry_arrowEndpoint, ← ι₁_braiding_eq_leftCylinderEndpoint,
      Category.assoc, SymmetricCategory.symmetry_assoc, ← h₁, ← Category.assoc]
    congr 1

variable {p f u₀} (c : Contraction p f u₀)

/-- Center followed by first projection, the prescribed transport. -/
def transport : Δ[0] ⟶ Value p f 0 := c.center ≫ first p f u₀

/-- Interpret first-path-Σ on the path supplied by this contraction. -/
def uniqueness (a : Action (first p f u₀)) : Lifts p f u₀ ⟶ paths (Value p f 0) :=
  c.shrink ≫ a.term

/-- Endpoint evaluation applied throughout the chosen contraction. -/
def projected : Lifts p f u₀ ⟶ paths (Value p f 0) :=
  c.shrink ≫ (ihom Δ[1]).map (first p f u₀)

abbrev basePoint (p : E ⟶ B) (f : Δ[1] ⟶ B) (u₀ : Δ[0] ⟶ Value p f 1) : Lifts p f u₀ ⟶ Δ[0] := pullback.snd (edgeSectionEvaluation p f 1) u₀

theorem prescribed (a : Action (first p f u₀)) :
    uniqueness c a ≫ arrowEndpoints _ =
      CartesianMonoidalCategory.lift (basePoint p f u₀ ≫ transport c) (first p f u₀) := by
  rw [uniqueness, Category.assoc, a.endpoints]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [motive, Category.assoc, lift_fst, lift_snd, ← Category.assoc c.shrink, c.start,
      c.finish, Category.id_comp, transport, basePoint]

/-- A single homotopy for all lifts, which also restricts to the specified contraction
under every change of parameter. The last clause expresses computation over any
family on which the contraction itself is reflexivity. -/
theorem uniqueness_relative (hp : leftFibrations p) (a : Action (first p f u₀)) :
    ∃ H : Lifts p f u₀ ⟶ paths (paths (Value p f 0)),
      H ≫ arrowEndpoint _ 0 = uniqueness c a ∧
      H ≫ arrowEndpoint _ 1 = projected c ∧
      H ≫ (ihom Δ[1]).map (arrowEndpoints _) =
        CartesianMonoidalCategory.lift (basePoint p f u₀ ≫ transport c) (first p f u₀) ≫
          constantPath _ ∧
      ∀ {T : SSet.{u}} (k : T ⟶ Lifts p f u₀) (z : T ⟶ Lifts p f u₀),
        k ≫ c.shrink = z ≫ constantPath _ →
        k ≫ H = z ≫ first p f u₀ ≫ constantPath _ ≫ constantPath _ := by
  have := lifts_kan p f u₀ hp
  have : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  have := kanComplex_pullback_of_leftFibrations p hp (stdSimplex.δ (0 : Fin 2) ≫ f)
  obtain ⟨H, h₀, h₁, hb, hr⟩ := compare a
  refine ⟨c.shrink ≫ H, by rw [Category.assoc, h₀, uniqueness],
    by rw [Category.assoc, h₁, projected], ?_, ?_⟩
  · rw [Category.assoc, hb, ← prescribed c a, uniqueness]
    rw [Category.assoc, Category.assoc, ← Category.assoc a.term, a.endpoints]
  · intro T k z h
    rw [← Category.assoc, h, Category.assoc, hr]

end
end LeanFormalizations.Quasicategories.LiftPathInduction
