module

public import LeanFormalizations.Quasicategories.KanQuillenSliceModel
public import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.CoherentCylinder
import all LeanFormalizations.Quasicategories.PointUndercategoryEquivalence
import all LeanFormalizations.Quasicategories.OneSidedFactorizations
import Mathlib.CategoryTheory.Monoidal.Braided.PushoutObjObj
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# The second interval for right anodyne extensions

[Cisinski 4.1.6–7, pp. 138–139](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=154),
with the exactness and anodyne axioms of
[2.4.6–13, pp. 52–54](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=68),
30 July 2026. Use the nerve of the walking isomorphism on the left.
-/

public section

open CategoryTheory MorphismProperty Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories.RightAnodyneInterval

noncomputable section

/-- The chosen contraction map of J′ to the standard point. -/
abbrev collapse : coherentIso.{u} ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

/-- The two inclusions of the point in the walking isomorphism. -/
abbrev vertex (b : Bool) : Δ[0] ⟶ coherentIso.{u} :=
  SSet.const (if b then coherentIso.x₁ else coherentIso.x₀)

/-- The interval boundary. -/
abbrev ends : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ coherentIso.{u} :=
  coprod.desc (vertex false) (vertex true)

/-- The cylinder with J′ in the first factor. -/
abbrev cylinder : SSet.{u} ⥤ SSet.{u} := tensorLeft coherentIso

/-- Insert the indicated endpoint. -/
@[expose] def endpoint (b : Bool) : 𝟭 SSet.{u} ⟶ cylinder where
  app X := lift (SSet.const (if b then coherentIso.x₁ else coherentIso.x₀)) (𝟙 X)
  naturality X Y f := by
    change f ≫ _ = _ ≫ coherentIso ◁ f
    apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Project off the interval. -/
@[expose] def projection : cylinder.{u} ⟶ 𝟭 SSet.{u} where
  app X := snd _ X
  naturality X Y f := by
    change (coherentIso ◁ f) ≫ _ = _ ≫ f
    simp

/-- The boundary of the cylinder at X. -/
abbrev boundaryMap (X : SSet.{u}) : X ⨿ X ⟶ cylinder.obj X :=
  coprod.desc ((endpoint false).app X) ((endpoint true).app X)

/-- The cylinder is a factorization of the fold by a mono and a retraction. -/
theorem boundary_projection (X : SSet.{u}) :
    Mono (boundaryMap X) ∧ boundaryMap X ≫ projection.app X = coprod.desc (𝟙 X) (𝟙 X) := by
  constructor
  · have : Mono (attachEnds X) := mono_attachEnds X
    have h : boundaryMap X ≫ (β_ coherentIso X).hom = attachEnds X := by
      ext <;> simp [boundaryMap, endpoint, attachEnds, coherentEnd]
    exact mono_of_mono_fac h
  · ext <;> simp [boundaryMap, endpoint, projection]

/-- The two interval vertices form a monomorphism from the coproduct. -/
theorem mono_ends : Mono ends.{u} := by
  have : Mono (boundaryMap (Δ[0] : SSet.{u})) := (boundary_projection _).1
  have h : ends ≫ lift (𝟙 coherentIso.{u}) collapse = boundaryMap Δ[0] := by
    apply coprod.hom_ext <;> rw [← Category.assoc] <;>
      simp only [ends, boundaryMap, coprod.inl_desc, coprod.inr_desc] <;>
      apply CartesianMonoidalCategory.hom_ext
    all_goals simp [endpoint, vertex]
  exact mono_of_mono_fac h

/-- DH1. -/
theorem preserves :
    PreservesColimitsOfSize.{u,u} cylinder.{u} ∧ cylinder.{u}.PreservesMonomorphisms :=
  ⟨inferInstance, inferInstance⟩

/-- DH2. In fact the endpoint squares are cartesian for arbitrary arrows. -/
theorem cartesian (b : Bool) {X Y : SSet.{u}} (i : X ⟶ Y) :
    IsPullback i ((endpoint b).app X) ((endpoint b).app Y) (cylinder.map i) := by
  apply IsPullback.mk' ((endpoint b).naturality i)
  · intro T f g _ h
    simpa [endpoint] using congrArg (· ≫ snd coherentIso X) h
  · intro T a d h
    refine ⟨d ≫ snd coherentIso X, ?_, ?_⟩
    · simpa [endpoint, cylinder] using (congrArg (· ≫ snd coherentIso Y) h).symm
    · apply CartesianMonoidalCategory.hom_ext
      · simpa [endpoint, cylinder] using congrArg (· ≫ fst coherentIso Y) h
      · simp [endpoint]

/-- The point is the unit of the cartesian product. -/
@[expose] def pointIso (X : SSet.{u}) : X ≅ (Δ[0] : SSet.{u}) ⊗ X where
  hom := lift (stdSimplex.isTerminalObj₀.from X) (𝟙 X)
  inv := snd _ _
  hom_inv_id := by simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp

/-- Inserting a vertex is the tensor of the vertex inclusion with X, after
the canonical identification of X with the product of the point and X. -/
theorem endpoint_eq (b : Bool) (X : SSet.{u}) :
    (endpoint b).app X = (pointIso X).hom ≫ vertex b ▷ X := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [pointIso, endpoint, vertex]

private theorem collapse_rlp : (monomorphisms SSet.{u}).rlp collapse := by
  let e := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀.{u}
  rw [stdSimplex.isTerminalObj₀.hom_ext collapse (terminal.from _ ≫ e.hom)]
  exact (monomorphisms SSet).rlp.comp_mem _ _ coherentIso.rlp_terminal_from (rlp_of_isIso _ _)

/-- J′ is Kan and its map to the actual standard point is a simplicial
homotopy equivalence. -/
theorem contractible :
    coherentIso.{u}.KanComplex ∧ HasSimplicialHomotopyInverse collapse.{u} :=
  ⟨(modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from),
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ collapse_rlp⟩

/-- The left cylinder projection is a trivial fibration in the named model. -/
theorem projection_trivial (X : SSet.{u}) :
    (@trivialFibrations SSet _ KanQuillen.model.categoryWithFibrations
      KanQuillen.model.categoryWithWeakEquivalences) (projection.app X) := by
  let _ : ModelCategory SSet.{u} := KanQuillen.model
  change trivialFibrations SSet (snd coherentIso X)
  rw [← cofibrations_rlp]
  have h : snd coherentIso X = (β_ coherentIso X).hom ≫ fst X coherentIso := by simp
  rw [h]
  exact (monomorphisms SSet).rlp.comp_mem _ _ (rlp_of_isIso _ _) (coherentIso.rlp_cylinder_fst X)

/-- Both endpoints are sections of the trivial fibration to the point. -/
theorem vertex_right (b : Bool) : rightAnodyneExtensions (vertex.{u} b) :=
  rightAnodyneExtensions_of_section collapse_rlp _ (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- An1 with the tensor factors in the order of the source. -/
theorem endpoint_product (b : Bool) {X Y : SSet.{u}} {i : X ⟶ Y} [Mono i]
    (sq : (curriedTensor SSet).PushoutObjObj (vertex b) i) :
    rightAnodyneExtensions sq.ι := by
  have h := rightAnodyneExtensions_cartesianPushoutProduct (vertex_right b) sq.flipTensor
  rw [Functor.PushoutObjObj.flipTensor_ι] at h
  exact (rightFibrations.llp.cancel_right_of_respectsIso _ _).1 h

/-- An2 for the full boundary of the interval. -/
theorem boundary_product {X Y : SSet.{u}} {i : X ⟶ Y} (hi : rightAnodyneExtensions i)
    (sq : (curriedTensor SSet).PushoutObjObj ends i) :
    rightAnodyneExtensions sq.ι := by
  have : Mono ends.{u} := mono_ends
  exact rightAnodyneExtensions_cartesianPushoutProduct hi sq

/-- The three conditions of 2.4.11 specialized to J′. An0 uses a small
family of monomorphisms, not an arbitrary lifting class. -/
structure IsIntervalAnodyne (W : MorphismProperty SSet.{u}) : Prop where
  an0 : ∃ G : MorphismProperty SSet.{u}, IsSmall.{u} G ∧ G ≤ monomorphisms _ ∧ W = G.rlp.llp
  an1 : ∀ (b : Bool) {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i]
    (sq : (curriedTensor SSet).PushoutObjObj (vertex b) i), W sq.ι
  an2 : ∀ {X Y : SSet.{u}} (i : X ⟶ Y), W i →
    ∀ sq : (curriedTensor SSet).PushoutObjObj ends i, W sq.ι

private theorem positive_horns_le : rightHornInclusions.{u} ≤ modelCategoryQuillen.J :=
  fun _ _ _ ⟨i, _⟩ ↦ modelCategoryQuillen.horn_ι_mem_J _ i

private theorem small_horns : IsSmall.{u} rightHornInclusions.{u} := by
  have : HasSmallObjectArgument.{u} rightHornInclusions.{u} :=
    hornSubfamilyHasSmallObjectArgument _ positive_horns_le
  exact IsCardinalForSmallObjectArgument.isSmall (smallObjectκ.{u} rightHornInclusions)

/-- The right anodyne class satisfies all three axioms for J′. -/
theorem intervalAnodyne : IsIntervalAnodyne rightAnodyneExtensions.{u} where
  an0 := ⟨rightHornInclusions, small_horns,
    positive_horns_le.trans modelCategoryQuillen.J_le_monomorphisms, rfl⟩
  an1 b := fun _ _ sq ↦ endpoint_product b sq
  an2 _ hi sq := boundary_product hi sq

/-- Cisinski 4.1.7. The existing right anodyne extensions are the least
class of J′-anodyne extensions containing the horns with positive index. -/
theorem isLeast :
    IsLeast {W : MorphismProperty SSet.{u} | IsIntervalAnodyne W ∧ rightHornInclusions ≤ W}
      rightAnodyneExtensions := by
  refine ⟨⟨intervalAnodyne, le_llp_rlp _⟩, ?_⟩
  intro W h
  obtain ⟨G, _, _, hG⟩ := h.1.an0
  refine (antitone_llp (antitone_rlp h.2)).trans ?_
  rw [hG, llp_rlp_llp]

/-- Equality with the class defined by intersecting all admissible classes. -/
theorem intervalAnodyne_sInf_eq :
    sInf {W : MorphismProperty SSet.{u} | IsIntervalAnodyne W ∧ rightHornInclusions ≤ W} =
      rightAnodyneExtensions := isLeast.csInf_eq

/-- The first family in 4.1.6. This includes both endpoint maps at n = 0. -/
abbrev box (b : Bool) (n : ℕ) :=
  Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (vertex b) (boundary n).ι

/-- The two printed families in 4.1.6. -/
abbrev generators : MorphismProperty SSet.{u} :=
  ofHoms (fun p : Bool × ℕ ↦ (box p.1 p.2).ι) ⊔ rightHornInclusions

/-- Adding the endpoint boxes to the positive horns does not change the
right lifting class. -/
theorem generators_rlp : generators.{u}.rlp = rightFibrations := by
  refine le_antisymm (antitone_rlp le_sup_right) ?_
  intro X Y p hp A B i hi
  rcases hi with h | h
  · exact ((ofHoms_le_iff _ rightAnodyneExtensions).2
      (fun q : Bool × ℕ ↦ endpoint_product q.1 (box q.1 q.2)) i h) p hp
  · exact hp i h

/-- The two families themselves give small monomorphism generators for An0. -/
theorem presentation :
    IsSmall.{u} generators.{u} ∧ generators.{u} ≤ monomorphisms _ ∧
    rightAnodyneExtensions.{u} = generators.rlp.llp := by
  have e : rightAnodyneExtensions.{u} = generators.rlp.llp := by rw [generators_rlp]; rfl
  refine ⟨?_, ?_, e⟩
  · have : IsSmall.{u} rightHornInclusions.{u} := small_horns
    exact ⟨small_union.{u} (ofHoms (fun p : Bool × ℕ ↦ (box.{u} p.1 p.2).ι)).toSet
      rightHornInclusions.{u}.toSet⟩
  · have hm : anodyneExtensions.{u} ≤ monomorphisms _ :=
      fun _ _ f hf ↦ ((anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map f).1 hf).1
    apply le_trans _ (rightAnodyneExtensions_le_anodyneExtensions.trans hm)
    rw [e]
    exact le_llp_rlp _

/-- The two printed families generate the same class even in the explicit
cellular presentation by retracts of transfinite compositions of pushouts
of small coproducts. -/
theorem cells :
    (transfiniteCompositions.{u} (coproducts.{u} generators.{u}).pushouts).retracts =
      rightAnodyneExtensions := by
  apply le_antisymm
  · have h : generators.{u} ≤ rightAnodyneExtensions := by
      rw [presentation.2.2]
      exact le_llp_rlp _
    unfold rightAnodyneExtensions at h ⊢
    exact retracts_le_iff.mpr (transfiniteCompositions_le_iff.mpr
      (pushouts_le_iff.mpr (coproducts_le_iff.mpr h)))
  · rw [rightAnodyne_eq_rightHornCells]
    exact retracts_monotone (transfiniteCompositions_monotone
      (pushouts_monotone (coproducts_monotone le_sup_right)))

/-- The comparison class in the cellular leastness tests below. We make
small coproduct stability explicit (cf. 2.1.3) and use Mathlib's continuous
well-ordered chains for transfinite composition. -/
structure CellClosed (W : MorphismProperty SSet.{u}) : Prop where
  sums : IsStableUnderCoproducts.{u} W
  cobase : W.IsStableUnderCobaseChange
  transfinite : IsStableUnderTransfiniteComposition.{u} W
  retract : W.IsStableUnderRetracts

/-- Both the positive horns alone and the enlarged family of 4.1.6
generate the same least cellularly closed class. -/
theorem least_cells (G : MorphismProperty SSet.{u})
    (h₁ : rightHornInclusions ≤ G) (h₂ : G ≤ generators) :
    IsLeast {W : MorphismProperty SSet.{u} | CellClosed W ∧ G ≤ W} rightAnodyneExtensions := by
  constructor
  · refine ⟨?_, h₂.trans ?_⟩
    · unfold rightAnodyneExtensions
      exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
    · rw [presentation.2.2]
      exact le_llp_rlp _
  · rintro W ⟨⟨_, _, _, _⟩, hW⟩
    rw [rightAnodyne_eq_rightHornCells]
    exact retracts_le_iff.mpr (transfiniteCompositions_le_iff.mpr
      (pushouts_le_iff.mpr (coproducts_le_iff.mpr (h₁.trans hW))))

end

end LeanFormalizations.Quasicategories.RightAnodyneInterval
