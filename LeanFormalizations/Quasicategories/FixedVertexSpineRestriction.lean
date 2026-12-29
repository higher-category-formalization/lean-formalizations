module

public import LeanFormalizations.Quasicategories.FixedVertexCorePullbacks
public import LeanFormalizations.Quasicategories.KanQuillenSliceModel
public import LeanFormalizations.Quasicategories.SpineInternalHomComparison

import LeanFormalizations.Quasicategories.FunctionSpaceCoreRestrictionPullback
import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms

/-!
# Restricting fixed vertices from a simplex to its spine

Cisinski (3.7.7.3). Restriction gives pullback squares on the actual
equivalence cores and then on the fibers over the prescribed vertices.
After identifying the spine fiber with the consecutive cylinder mapping
spaces, all three vertical restrictions are Kan–Quillen trivial fibrations.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

noncomputable section

namespace LeanFormalizations.Quasicategories.SimplexCoordinate.FixedVertexCore

/-- The restriction induced by the literal inclusion of the spine. -/
abbrev spineRestriction (n : ℕ) (X : SSet.{u}) :
    (ihom (Δ[n + 2] : SSet.{u})).obj X ⟶ (ihom (spineSubcomplex (n + 2) : SSet.{u})).obj X :=
  (pre (spineSubcomplex.{u} (n + 2)).ι).app X

/-- The restriction induced on the actual cores of the function spaces. -/
abbrev spineCoreRestriction (n : ℕ) (X : SSet.{u}) :
    (equivalenceCore ((ihom (Δ[n + 2] : SSet.{u})).obj X) : SSet.{u}) ⟶
      (equivalenceCore ((ihom (spineSubcomplex (n + 2) : SSet.{u})).obj X) : SSet.{u}) :=
  equivalenceCoreMap (spineRestriction n X)

private theorem spineInclusion_orderedVertex (n : ℕ) (i : ULift.{u} (Fin (n + 3))) :
    (spineSubcomplex.{u} (n + 2)).ι.app (op ⦋0⦌)
      (liftedSpineVertices.{u} (n + 1) i) = liftedSimplexVertices.{u} (n + 1) i := by
  rw [liftedSpineVertices_apply, liftedSimplexVertices_apply]
  exact spinePath_vertex_coe (n + 2) i.down

private theorem spineInclusion_surjective (n : ℕ) :
    Function.Surjective ((spineSubcomplex.{u} (n + 2)).ι.app (op ⦋0⦌)) := by
  intro x
  refine ⟨liftedSpineVertices.{u} (n + 1) ((liftedSimplexVertices.{u} (n + 1)).symm x), ?_⟩
  rw [spineInclusion_orderedVertex, Equiv.apply_symm_apply]

/-- The right square in (3.7.7.3) is the pullback along the actual spine core inclusion. -/
theorem isPullback_spineCoreRestriction (n : ℕ) (X : SSet.{u}) [X.Quasicategory] :
    IsPullback (equivalenceCore ((ihom (Δ[n + 2] : SSet.{u})).obj X)).ι
      (spineCoreRestriction n X) (spineRestriction n X)
      (equivalenceCore ((ihom (spineSubcomplex (n + 2) : SSet.{u})).obj X)).ι :=
  isPullback_equivalenceCore_ihom_pre_of_surjective_vertices _ (spineInclusion_surjective n)

/-- Restriction to the spine preserves the ordered evaluation at every original vertex. -/
theorem spineCoreRestriction_comp_orderedCoreEval (n : ℕ) (X : SSet.{u}) :
    spineCoreRestriction n X ≫ orderedCoreEval (liftedSpineVertices.{u} (n + 1)) X =
      orderedCoreEval (liftedSimplexVertices.{u} (n + 1)) X := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, orderedCoreEval_π, orderedCoreEval_π]
  change equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _ =
    equivalenceCoreFunctor.map _
  rw [← Functor.map_comp, spineRestriction, PointwiseIsomorphisms.evaluation_precomposition,
    spineInclusion_orderedVertex]

private theorem isPullback_fixedVertexCoreTotal (n : ℕ) {X : SSet.{u}}
    (a : Fin (n + 3) → X _⦋0⦌) :
    IsPullback
      (pullback.fst (orderedCoreEval (liftedSimplexVertices.{u} (n + 1)) X)
        (orderedCorePoint (a ∘ ULift.down)))
      (pullback.snd (orderedCoreEval (liftedSimplexVertices.{u} (n + 1)) X)
        (orderedCorePoint (a ∘ ULift.down)))
      (spineCoreRestriction n X ≫ orderedCoreEval (liftedSpineVertices.{u} (n + 1)) X)
      (orderedCorePoint (a ∘ ULift.down)) := by
  rw [spineCoreRestriction_comp_orderedCoreEval]
  exact isPullback_fixedCore (liftedSimplexVertices.{u} (n + 1)) (a ∘ ULift.down)

/-- The comparison of strict fibers over the same tuple point. -/
def fixedVertexCoreRestriction (n : ℕ) {X : SSet.{u}} (a : Fin (n + 3) → X _⦋0⦌) :
    fixedCore (liftedSimplexVertices.{u} (n + 1)) (a ∘ ULift.down) ⟶
      fixedCore (liftedSpineVertices.{u} (n + 1)) (a ∘ ULift.down) :=
  (isPullback_fixedCore (liftedSpineVertices.{u} (n + 1)) (a ∘ ULift.down)).lift
    (pullback.fst _ _ ≫ spineCoreRestriction n X) (pullback.snd _ _)
    (by rw [Category.assoc, (isPullback_fixedVertexCoreTotal n a).w])

private theorem isPullback_fixedVertexCoreRestriction (n : ℕ) {X : SSet.{u}}
    (a : Fin (n + 3) → X _⦋0⦌) :
    IsPullback
      (pullback.fst (orderedCoreEval (liftedSimplexVertices.{u} (n + 1)) X)
        (orderedCorePoint (a ∘ ULift.down)))
      (fixedVertexCoreRestriction n a) (spineCoreRestriction n X)
      (pullback.fst (orderedCoreEval (liftedSpineVertices.{u} (n + 1)) X)
        (orderedCorePoint (a ∘ ULift.down))) :=
  (isPullback_fixedVertexCoreTotal n a).of_bot'
    (isPullback_fixedCore (liftedSpineVertices.{u} (n + 1)) (a ∘ ULift.down))

/-- The actual left vertical map of (3.7.7.3), with the spine fiber written as a product. -/
def fixedVertexSpineRestriction (n : ℕ) {X : SSet.{u}} [X.Quasicategory]
    (a : Fin (n + 3) → X _⦋0⦌) :
    fixedCore (liftedSimplexVertices.{u} (n + 1)) (a ∘ ULift.down) ⟶
      ∏ᶜ spineFactors a :=
  fixedVertexCoreRestriction n a ≫ (fixedSpineCoreIsoProduct a).hom

/-- The product in (3.7.7.3) includes into the actual spine function-space core. -/
def fixedSpineProductToCore (n : ℕ) {X : SSet.{u}} [X.Quasicategory]
    (a : Fin (n + 3) → X _⦋0⦌) :
    (∏ᶜ spineFactors a) ⟶
      (equivalenceCore ((ihom (spineSubcomplex (n + 2) : SSet.{u})).obj X) : SSet.{u}) :=
  (fixedSpineCoreIsoProduct a).inv ≫ pullback.fst _ _

/-- The left square in (3.7.7.3) is the base change of core restriction at the actual product. -/
theorem isPullback_fixedVertexSpineRestriction (n : ℕ) {X : SSet.{u}} [X.Quasicategory]
    (a : Fin (n + 3) → X _⦋0⦌) :
    IsPullback
      (pullback.fst (orderedCoreEval (liftedSimplexVertices.{u} (n + 1)) X)
        (orderedCorePoint (a ∘ ULift.down)))
      (fixedVertexSpineRestriction n a) (spineCoreRestriction n X) (fixedSpineProductToCore n a) :=
  (isPullback_fixedVertexCoreRestriction n a).of_iso (Iso.refl _) (Iso.refl _)
    (fixedSpineCoreIsoProduct a) (Iso.refl _)
    (by simp) (by simp [fixedVertexSpineRestriction]) (by simp)
    (by simp [fixedSpineProductToCore])

/-- Each component of the actual comparison restricts to the original consecutive edge. -/
theorem fixedVertexSpineRestriction_component (n : ℕ) {X T : SSet.{u}} [X.Quasicategory]
    (a : Fin (n + 3) → X _⦋0⦌)
    (f : T ⟶ fixedCore (liftedSimplexVertices.{u} (n + 1)) (a ∘ ULift.down))
    (i : Fin (n + 2)) :
    (cylinderMappingFiberHomEquiv (a i.castSucc) (a i.succ)
      (f ≫ fixedVertexSpineRestriction n a ≫ Pi.π (spineFactors a) i)).val =
      SSet.yonedaEquiv.symm ((spinePath (n + 2)).arrow i) ▷ T ≫
        uncurry (f ≫ pullback.fst (orderedCoreEval (liftedSimplexVertices.{u} (n + 1)) X)
          (orderedCorePoint (a ∘ ULift.down)) ≫
          (equivalenceCore ((ihom (Δ[n + 2] : SSet.{u})).obj X)).ι ≫ spineRestriction n X) := by
  rw [fixedVertexSpineRestriction, Category.assoc (fixedVertexCoreRestriction n a),
    ← Category.assoc f, fixedSpineCoreIsoProduct_component, Category.assoc f,
    ← Category.assoc (fixedVertexCoreRestriction n a),
    (isPullback_fixedVertexCoreRestriction n a).w.symm, Category.assoc, equivalenceCoreMap_ι]

private theorem rlp_monomorphisms_spineCoreRestriction (n : ℕ) (X : SSet.{u}) [X.Quasicategory] :
    (monomorphisms SSet.{u}).rlp (spineCoreRestriction n X) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_spineCoreRestriction n X)
    (rlp_monomorphisms_pre_spineSubcomplex n X)

attribute [local instance] KanQuillen.model

private theorem trivialFibrations_of_rlp_monomorphisms {A B : SSet.{u}} {p : A ⟶ B}
    (h : (monomorphisms SSet.{u}).rlp p) : trivialFibrations SSet.{u} p := by
  rwa [← modelCategoryQuillen.cofibrations_eq, cofibrations_rlp] at h

/-- All vertical maps in (3.7.7.3) are Kan–Quillen trivial fibrations. -/
theorem trivialFibrations_spineComparison (n : ℕ) {X : SSet.{u}} [X.Quasicategory]
    (a : Fin (n + 3) → X _⦋0⦌) :
    trivialFibrations SSet.{u} (spineRestriction n X) ∧
      trivialFibrations SSet.{u} (spineCoreRestriction n X) ∧
      trivialFibrations SSet.{u} (fixedVertexSpineRestriction n a) :=
  ⟨trivialFibrations_of_rlp_monomorphisms (rlp_monomorphisms_pre_spineSubcomplex n X),
    trivialFibrations_of_rlp_monomorphisms (rlp_monomorphisms_spineCoreRestriction n X),
    trivialFibrations_of_rlp_monomorphisms ((monomorphisms SSet.{u}).rlp.of_isPullback
      (isPullback_fixedVertexSpineRestriction n a) (rlp_monomorphisms_spineCoreRestriction n X))⟩

end LeanFormalizations.Quasicategories.SimplexCoordinate.FixedVertexCore
