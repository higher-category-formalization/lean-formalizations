module

public import LeanFormalizations.Quasicategories.SimplicialMappingPathComparison
import all LeanFormalizations.Quasicategories.SimplicialMappingPathComparison
public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
/-!
# Substitution in the path calculation of covariant uniqueness

For a fixed base arrow the lifts form a dependent sum over each starting
value. Thus the path used in first-path-Σ in rzk-shott, 08-covariant, must
project to a constant path of starting values. We identify the context of
these paths after a change of inputs, then interpret the ap filler of
01-paths and its relative comparison on the whole family.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen
universe u

namespace LeanFormalizations.Quasicategories.CovariantPathSubstitution
open SimplicialMappingPath
noncomputable section

variable {L U V T D : SSet.{u}} (q : L ⟶ U)

/-- Identity context in the family q. The first projection remembers the entire lift path. -/
abbrev Vertical := pullback ((ihom Δ[1]).map q) (constantPath U)
abbrev track : Vertical q ⟶ paths L := pullback.fst _ _
abbrev input : Vertical q ⟶ U := pullback.snd _ _

@[reassoc] theorem fixed : track q ≫ (ihom Δ[1]).map q = input q ≫ constantPath U :=
  pullback.condition

/-- Project to either lift on the boundary of the identity context. -/
def endpoint (i : Fin 2) : Vertical q ⟶ L := track q ≫ arrowEndpoint _ i

@[reassoc (attr := simp)] theorem endpoint_over (i : Fin 2) :
    endpoint q i ≫ q = input q := by
  rw [endpoint, Category.assoc, ← arrowEndpoint_postcomp, ← Category.assoc, fixed,
    Category.assoc, constantPath_endpoint, Category.comp_id]

/-- Reflexivity in the family. -/
def refl : L ⟶ Vertical q := pullback.lift (constantPath L) q (constantPath_naturality q)

@[reassoc (attr := simp)] theorem refl_track : refl q ≫ track q = constantPath L :=
  pullback.lift_fst ..
@[reassoc (attr := simp)] theorem refl_input : refl q ≫ input q = q := pullback.lift_snd ..
@[reassoc (attr := simp)] theorem refl_endpoint (i : Fin 2) :
    refl q ≫ endpoint q i = 𝟙 L := by simp [endpoint]

variable {q}

/-- Reindex a vertical path along a commuting square of families. -/
def restrict {q' : D ⟶ T} (l : D ⟶ L) (u : T ⟶ U) (w : l ≫ q = q' ≫ u) :
    Vertical q' ⟶ Vertical q :=
  pullback.lift (track q' ≫ (ihom Δ[1]).map l) (input q' ≫ u)
    (by rw [Category.assoc, ← Functor.map_comp, w, Functor.map_comp, ← Category.assoc,
      fixed, Category.assoc, constantPath_naturality, Category.assoc])

variable {q' : D ⟶ T} {l : D ⟶ L} {u : T ⟶ U} (w : l ≫ q = q' ≫ u)

@[reassoc (attr := simp)] theorem restrict_track :
    restrict l u w ≫ track q = track q' ≫ (ihom Δ[1]).map l := pullback.lift_fst ..
@[reassoc (attr := simp)] theorem restrict_input :
    restrict l u w ≫ input q = input q' ≫ u := pullback.lift_snd ..
@[reassoc (attr := simp)] theorem restrict_endpoint (i : Fin 2) :
    restrict l u w ≫ endpoint q i = endpoint q' i ≫ l := by
  rw [endpoint, restrict_track_assoc, arrowEndpoint_postcomp, endpoint, Category.assoc]

/-- Reflexivity restricts exactly for every square of families. -/
theorem reflexivity_substitution : refl q' ≫ restrict l u w = l ≫ refl q := by
  apply pullback.hom_ext
  · change refl q' ≫ restrict l u w ≫ track q = l ≫ refl q ≫ track q
    rw [restrict_track, refl_track_assoc, constantPath_naturality, refl_track]
  · change refl q' ≫ restrict l u w ≫ input q = l ≫ refl q ≫ input q
    rw [restrict_input, refl_input_assoc, refl_input, w]

/-- Relative paths commute with arbitrary pullback. No fibrancy of the new context. -/
theorem vertical_substitution (sq : IsPullback l q' q u) :
    IsPullback (restrict l u sq.w) (input q') (input q) u := by
  let S := sq.map (ihom Δ[1])
  refine IsPullback.mk' (restrict_input sq.w) ?_ ?_
  · intro A x y h k
    apply pullback.hom_ext
    · apply S.hom_ext
      · change (x ≫ track q') ≫ _ = (y ≫ track q') ≫ _
        rw [Category.assoc, Category.assoc, ← restrict_track sq.w,
          ← Category.assoc, ← Category.assoc y, h]
      · change (x ≫ track q') ≫ _ = (y ≫ track q') ≫ _
        rw [Category.assoc, Category.assoc, fixed, ← Category.assoc,
          ← Category.assoc y, k]
    · exact k
  · intro A a b h
    let t := S.lift (a ≫ track q) (b ≫ constantPath T) (by
      rw [Category.assoc, fixed, Category.assoc, constantPath_naturality, ← Category.assoc,
        ← Category.assoc b, h])
    let g : A ⟶ Vertical q' := pullback.lift t b (S.lift_snd ..)
    refine ⟨g, ?_, pullback.lift_snd ..⟩
    apply pullback.hom_ext
    · change (g ≫ restrict l u sq.w) ≫ track q = a ≫ track q
      rw [Category.assoc, restrict_track, ← Category.assoc]
      exact (congrArg (· ≫ (ihom Δ[1]).map l) (show g ≫ track q' = t from
        pullback.lift_fst ..)).trans (S.lift_fst ..)
    · change (g ≫ restrict l u sq.w) ≫ input q = a ≫ input q
      rw [Category.assoc, restrict_input, ← Category.assoc, h]
      exact congrArg (· ≫ u) (show g ≫ input q' = b from pullback.lift_snd ..)

set_option backward.isDefEq.respectTransparency false in
private theorem start_trivial [Fibration q] :
    (monomorphisms SSet.{u}).rlp (endpoint q 0) := by
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hw : a ≫ track q ≫ arrowEndpoint L 0 = i ≫ b := sq.w
  have hv : a ≫ input q = i ≫ b ≫ q := by
    simpa only [Category.assoc, endpoint_over] using congrArg (· ≫ q) sq.w
  obtain ⟨m, hm, hq, he⟩ := exists_initialPathLift i q (a ≫ track q)
    (b ≫ q ≫ constantPath U) b (by rw [Category.assoc, hw])
    (by rw [Category.assoc, fixed, ← Category.assoc, hv, Category.assoc, Category.assoc])
    (by simp)
  let z : B ⟶ Vertical q := pullback.lift m (b ≫ q) (by rw [hq, Category.assoc])
  have zt : z ≫ track q = m := pullback.lift_fst ..
  have zi : z ≫ input q = b ≫ q := pullback.lift_snd ..
  refine ⟨⟨⟨z, ?_, by rw [endpoint, ← Category.assoc, zt, he]⟩⟩⟩
  apply pullback.hom_ext
  · exact (Category.assoc i z (track q)).trans ((congrArg (i ≫ ·) zt).trans hm)
  · exact (Category.assoc i z (input q)).trans ((congrArg (i ≫ ·) zi).trans hv.symm)

/-- Reflexivity is anodyne even when the total object and its base are not Kan. -/
theorem relative_refl_anodyne (q : L ⟶ U) [Fibration q] : anodyneExtensions (refl q) := by
  have h := refl_endpoint q 0
  have : Mono (refl q) := mono_of_mono_fac h
  apply anodyneExtensions_of_mono_of_isIso_toKanHomotopyCategory_map
  have : IsIso (toKanHomotopyCategory.map (endpoint q 0)) :=
    isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      (categoricalEquivalence_of_rlp_monomorphisms start_trivial)
  have : IsIso (toKanHomotopyCategory.map (refl q) ≫
      toKanHomotopyCategory.map (endpoint q 0)) := by
    rw [← Functor.map_comp, h, CategoryTheory.Functor.map_id]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (endpoint q 0))

/-- A chosen eliminator for the first projection, on paths over fixed starting
data. The three equations are exactly the two values of the motive and the
specified action on reflexivity. -/
structure Action (q : L ⟶ U) (r : L ⟶ V) where
  term : Vertical q ⟶ paths V
  initial : term ≫ arrowEndpoint _ 0 = endpoint q 0 ≫ r
  final : term ≫ arrowEndpoint _ 1 = endpoint q 1 ≫ r
  beta : refl q ≫ term = r ≫ constantPath V

/-- Postcompose the entire vertical path with endpoint evaluation. -/
def evaluation (q : L ⟶ U) (r : L ⟶ V) : Action q r where
  term := track q ≫ (ihom Δ[1]).map r
  initial := by rw [Category.assoc, arrowEndpoint_postcomp, endpoint, Category.assoc]
  final := by rw [Category.assoc, arrowEndpoint_postcomp, endpoint, Category.assoc]
  beta := by rw [refl_track_assoc, constantPath_naturality]

/-- Interpret by relative lifting with the given computation rather than choosing
the postcomposition formula in advance. -/
theorem action_exists (q : L ⟶ U) [Fibration q] (r : L ⟶ V) [V.KanComplex] :
    Nonempty (Action q r) := by
  have : Fibration (arrowEndpoints V) := fibration_arrowEndpoints V
  have h := relative_refl_anodyne q
  rw [anodyneExtensions_eq_llp_rlp] at h
  have : HasLiftingProperty (refl q) (arrowEndpoints V) :=
    h _ ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance)
  let b := (evaluation q r).term ≫ arrowEndpoints V
  have sq : CommSq (r ≫ constantPath V) (refl q) (arrowEndpoints V) b := by
    constructor
    change (r ≫ constantPath V) ≫ _ = refl q ≫ (evaluation q r).term ≫ _
    rw [← Category.assoc (refl q), (evaluation q r).beta]
  have e := sq.fac_right
  change sq.lift ≫ arrowEndpoints V = (evaluation q r).term ≫ arrowEndpoints V at e
  have h₀ := congrArg (· ≫ fst V V) e
  have h₁ := congrArg (· ≫ snd V V) e
  simp only [arrowEndpoints, Category.assoc, lift_fst, lift_snd] at h₀ h₁
  exact ⟨⟨sq.lift, h₀.trans (evaluation q r).initial, h₁.trans (evaluation q r).final,
    sq.fac_left⟩⟩

variable {r : L ⟶ V}

/-- A single comparison before substituting the contraction. Its projection
to the endpoints is constant, and its entire restriction at refl is fixed. -/
structure Comparison (a : Action q r) where
  hom : Vertical q ⟶ paths (paths V)
  initial : hom ≫ arrowEndpoint _ 0 = a.term
  final : hom ≫ arrowEndpoint _ 1 = (evaluation q r).term
  boundary : hom ≫ (ihom Δ[1]).map (arrowEndpoints V) =
    (a.term ≫ arrowEndpoints V) ≫ constantPath _
  compute : refl q ≫ hom = r ≫ constantPath V ≫ constantPath _

theorem comparison_exists [Fibration q] [V.KanComplex] (a : Action q r) :
    Nonempty (Comparison a) := by
  have : Fibration (arrowEndpoints V) := fibration_arrowEndpoints V
  let e := evaluation q r
  have he : e.term ≫ arrowEndpoints V = a.term ≫ arrowEndpoints V := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, arrowEndpoints, lift_fst, a.initial, e.initial]
    · simp only [Category.assoc, arrowEndpoints, lift_snd, a.final, e.final]
  obtain ⟨H, hr, hb, h₀, h₁⟩ := exists_bothPathLift (refl q) (relative_refl_anodyne q)
    (arrowEndpoints V) (r ≫ constantPath V ≫ constantPath (paths V))
    ((a.term ≫ arrowEndpoints V) ≫ constantPath _) a.term e.term
    (by simp only [Category.assoc, constantPath_endpoint, Category.comp_id, a.beta])
    (by simp only [Category.assoc, constantPath_endpoint, Category.comp_id, e.beta])
    (by simp only [Category.assoc, constantPath_naturality, ← Category.assoc (refl q) a.term,
        a.beta])
    (by rw [Category.assoc, constantPath_endpoint, Category.comp_id])
    (by rw [Category.assoc, constantPath_endpoint, Category.comp_id, he])
  exact ⟨⟨H, h₀, h₁, hb, hr⟩⟩

/-- A substitute of the path action is determined by the old term, with no
second choice of diagonal filler. -/
def Action.subst (a : Action q r) (w : l ≫ q = q' ≫ u) : Action q' (l ≫ r) where
  term := restrict l u w ≫ a.term
  initial := by rw [Category.assoc, a.initial, restrict_endpoint_assoc]
  final := by rw [Category.assoc, a.final, restrict_endpoint_assoc]
  beta := by rw [← Category.assoc, reflexivity_substitution, Category.assoc, a.beta, Category.assoc]

/-- The corresponding comparison after substitution. -/
def Comparison.subst {a : Action q r} (C : Comparison a) (w : l ≫ q = q' ≫ u) :
    Comparison (a.subst w) where
  hom := restrict l u w ≫ C.hom
  initial := by rw [Category.assoc, C.initial]; rfl
  final := by
    rw [Category.assoc, C.final]
    simp only [evaluation, Functor.map_comp, ← Category.assoc, restrict_track]
  boundary := by simp only [Category.assoc, C.boundary, Action.subst]
  compute := by
    rw [← Category.assoc, reflexivity_substitution, Category.assoc, C.compute, Category.assoc]

/-- A single center and contraction over the entire input space. -/
structure Choice (q : L ⟶ U) where
  center : U ⟶ L
  sec : center ≫ q = 𝟙 U
  contraction : L ⟶ Vertical q
  initial : contraction ≫ endpoint q 0 = q ≫ center
  final : contraction ≫ endpoint q 1 = 𝟙 L

variable (c : Choice q)

@[reassoc (attr := simp)] theorem Choice.over : c.contraction ≫ input q = q := by
  rw [← endpoint_over q 1, ← Category.assoc c.contraction, c.final, Category.id_comp]

/-- Pull back the actual center and path of the supplied contraction. -/
def Choice.subst (sq : IsPullback l q' q u) : Choice q' where
  center := sq.lift (u ≫ c.center) (𝟙 _) (by simp [c.sec])
  sec := sq.lift_snd ..
  contraction := (vertical_substitution sq).lift (l ≫ c.contraction) q' (by rw [Category.assoc,
    c.over, sq.w])
  initial := by
    apply sq.hom_ext
    · rw [Category.assoc, Category.assoc, ← restrict_endpoint sq.w, ← Category.assoc,
        (vertical_substitution sq).lift_fst, Category.assoc, c.initial, sq.lift_fst, ← Category.assoc,
        sq.w, Category.assoc]
    · rw [Category.assoc, endpoint_over, (vertical_substitution sq).lift_snd, Category.assoc,
        sq.lift_snd, Category.comp_id]
  final := by
    apply sq.hom_ext
    · rw [Category.assoc, ← restrict_endpoint sq.w, ← Category.assoc,
        (vertical_substitution sq).lift_fst, Category.assoc, c.final, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, endpoint_over, (vertical_substitution sq).lift_snd, Category.id_comp]

variable (a : Action q r)

/-- Covariant transport is the first projection of the center. -/
def transport (r : L ⟶ V) : U ⟶ V := c.center ≫ r

/-- Interpret first-path-Σ on the actual contraction over the initial-value parameter. -/
def uniqueness : L ⟶ paths V := c.contraction ≫ a.term

@[reassoc] theorem uniqueness_start :
    uniqueness c a ≫ arrowEndpoint V 0 = q ≫ transport c r := by
  rw [uniqueness, Category.assoc, a.initial, ← Category.assoc, c.initial, Category.assoc, transport]

@[reassoc] theorem uniqueness_end : uniqueness c a ≫ arrowEndpoint V 1 = r := by
  rw [uniqueness, Category.assoc, a.final, ← Category.assoc, c.final, Category.id_comp]

/-- Substitution law for the chosen uniqueness path and transport. -/
theorem uniqueness_substitution (sq : IsPullback l q' q u) :
    transport (c.subst sq) (l ≫ r) = u ≫ transport c r ∧
    uniqueness (c.subst sq) (a.subst sq.w) = l ≫ uniqueness c a := by
  constructor
  · rw [transport, ← Category.assoc, transport]
    exact (congrArg (· ≫ r) (sq.lift_fst ..)).trans (Category.assoc _ _ _)
  · unfold uniqueness
    change (c.subst sq).contraction ≫ restrict l u sq.w ≫ a.term = _
    rw [← Category.assoc]
    exact (congrArg (· ≫ a.term) ((vertical_substitution sq).lift_fst ..)).trans
      (Category.assoc _ _ _)

variable {a} (C : Comparison a)

/-- The comparison of path induction with postcomposition, on this contraction. -/
def square : L ⟶ paths (paths V) := c.contraction ≫ C.hom

/-- Strict substitution of the comparison itself. The same H serves after reindexing. -/
theorem square_substitution (sq : IsPullback l q' q u) :
    square (c.subst sq) (C.subst sq.w) = l ≫ square c C := by
  change (c.subst sq).contraction ≫ restrict l u sq.w ≫ C.hom = _
  rw [← Category.assoc]
  exact (congrArg (· ≫ C.hom) ((vertical_substitution sq).lift_fst ..)).trans
    (Category.assoc _ _ _)

/-- Relative to the varying transported center, actual output, and every family
where the specified lift path computes reflexivity. -/
theorem square_relative :
    square c C ≫ arrowEndpoint _ 0 = uniqueness c a ∧
    square c C ≫ arrowEndpoint _ 1 = c.contraction ≫ track q ≫ (ihom Δ[1]).map r ∧
    square c C ≫ (ihom Δ[1]).map (arrowEndpoints V) =
      lift (q ≫ transport c r) r ≫ constantPath _ ∧
    ∀ {A : SSet.{u}} (k z : A ⟶ L), k ≫ c.contraction = z ≫ refl q →
      k ≫ square c C = z ≫ r ≫ constantPath V ≫ constantPath (paths V) := by
  refine ⟨by rw [square, Category.assoc, C.initial, uniqueness],
    by rw [square, Category.assoc, C.final]; rfl, ?_, ?_⟩
  · have b : uniqueness c a ≫ arrowEndpoints V = lift (q ≫ transport c r) r := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [arrowEndpoints, Category.assoc, lift_fst, lift_snd, uniqueness_start, uniqueness_end]
    rw [square, Category.assoc, C.boundary, ← Category.assoc, ← Category.assoc,
      ← b, uniqueness, Category.assoc]
  · intro A k z hz
    rw [square, ← Category.assoc, hz, Category.assoc, C.compute]

variable {E B : SSet.{u}} (p : E ⟶ B) (f : Δ[1] ⟶ B)

abbrev sourceEval := edgeSectionEvaluation p f 1
abbrev first := edgeSectionEvaluation p f 0

/-- Construct the source-indexed center and contraction supplied by covariance. -/
private theorem choice_of_trivial (q : L ⟶ U) (h : (monomorphisms SSet.{u}).rlp q) :
    Nonempty (Choice q) := by
  obtain ⟨s, H, hs, h₀, h₁, hb⟩ := exists_coherentSection_of_rlp_monomorphisms h
  let e : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := yonedaEquiv.symm coherentIso.hom.edge
  let K := (β_ (Δ[1] : SSet.{u}) L).hom ≫ L ◁ e ≫ H
  have hK : MonoidalClosed.curry K ≫ (ihom Δ[1]).map q = q ≫ constantPath U := by
    rw [← curry_natural_right, constantPath, ← curry_natural_left]
    congr 1
    unfold K
    simp only [Category.assoc, hb, whiskerLeft_fst_assoc, braiding_hom_fst_assoc, whiskerLeft_snd]
  let h' : L ⟶ Vertical q := pullback.lift (MonoidalClosed.curry K) q hK
  have ht : h' ≫ track q = MonoidalClosed.curry K := pullback.lift_fst ..
  refine ⟨⟨s, hs, h', ?_, ?_⟩⟩
  · rw [endpoint, ← Category.assoc, ht, curry_arrowEndpoint, ← ι₀_braiding_eq_leftCylinderEndpoint]
    unfold K
    rw [Category.assoc, SymmetricCategory.symmetry_assoc, ← h₀, ← Category.assoc]
    congr 1
  · rw [endpoint, ← Category.assoc, ht, curry_arrowEndpoint, ← ι₁_braiding_eq_leftCylinderEndpoint]
    unfold K
    rw [Category.assoc, SymmetricCategory.symmetry_assoc, ← h₁, ← Category.assoc]
    congr 1

/-- For the specified left fibration and base arrow all choices exist
simultaneously. Every prescribed contraction and every admissible filler
have a single relative comparison, chosen before any substitution. -/
theorem covariant_uniqueness (hp : leftFibrations p) :
    Nonempty (Choice (sourceEval p f)) ∧
    Nonempty (Action (sourceEval p f) (first p f)) ∧
    ∀ a : Action (sourceEval p f) (first p f), Nonempty (Comparison a) := by
  have h := rlp_monomorphisms_edgeSectionEvaluation_source p hp f
  have : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  have := kanComplex_pullback_of_leftFibrations p hp (stdSimplex.δ (1 : Fin 2) ≫ f)
  have : Fibration (sourceEval p f) := fibration_of_leftFibrations_of_kanComplex _
    (by
      rintro _ _ _ ⟨i, _⟩
      exact h _ (show Mono _ by infer_instance))
  have := kanComplex_pullback_of_leftFibrations p hp (stdSimplex.δ (0 : Fin 2) ≫ f)
  exact ⟨choice_of_trivial _ h, action_exists _ _, fun _ ↦ comparison_exists _⟩

end
end LeanFormalizations.Quasicategories.CovariantPathSubstitution
