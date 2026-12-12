module

public import LeanFormalizations.Quasicategories.RightMappingComparison
public import LeanFormalizations.Quasicategories.RightMappingSpacePullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Factoring the right mapping comparison through a relative cone

For a map p : T → S, attach a right cone on T to S along p. The Hom from
the image of x to the apex in the realization is the value at x used in
[straightening](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L117-L132).
We construct the [map from the Q-realization of the fiber](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L790-L801)
and prove the factorization in [HTT Proposition 2.2.4.1, p. 88](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=106).
Both factors use x as the intermediate evaluation point. Their inversion
under the hypotheses of the proposition remains separate.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories
open RightMappingComparison
attribute [local instance] enrichedFunctorCategory

noncomputable section

variable (R : SSet.{u} ⥤ SCat.{u}) (v : R ⋙ objects ≅ vertices)
variable {T S : SSet.{u}} (p : T ⟶ S) (x : S _⦋0⦌)

/-- Attach the cone on T along p. For the terminal map this is `rightMappingCone T`. -/
abbrev relativeRightCone : SSet.{u} := pushout (simplicialJoinInl T Δ[0]) p

namespace Straightening

/-- The base inclusion. -/
abbrev base : S ⟶ relativeRightCone p := pushout.inr _ _

/-- The map from the attached cone. -/
abbrev cone : simplicialJoin T Δ[0] ⟶ relativeRightCone p := pushout.inl _ _

/-- The original vertex of S inside the relative cone. -/
abbrev atBase : (relativeRightCone p) _⦋0⦌ := (base p).app (op ⦋0⦌) x

/-- The new cone vertex. -/
abbrev apex : (relativeRightCone p) _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialJoinInr T Δ[0] ≫ cone p)

/-- A left adjoint realizes the relative cone as the required enriched pushout. -/
theorem realization_isPushout {R : SSet.{u} ⥤ SCat.{u}} {N : SCat.{u} ⥤ SSet.{u}}
    (adj : R ⊣ N) :
    IsPushout (R.map (simplicialJoinInl T Δ[0])) (R.map p) (R.map (cone p)) (R.map (base p)) :=
  let : PreservesColimits R := adj.leftAdjoint_preservesColimits
  R.map_isPushout (IsPushout.of_hasPushout _ _)

/-- A simplex in the strict fiber contributes the cone on its underlying simplex. -/
def fiberLift :
    pullback p (SSet.const x : Δ[0] ⟶ S) ⟶ rightMappingSpace (atBase p x) (apex p) :=
  (rightMappingSpaceHomEquiv _ _ _).symm
    ⟨simplicialJoinBifunctor.map (pullback.fst _ _ ×ₘ 𝟙 Δ[0]) ≫ cone p, by
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, cone,
        pushout.condition, ← Category.assoc, pullback.condition,
        SSet.comp_const, SSet.const_comp], by
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]⟩

/-- The join map representing the lift is induced by the fiber projection. -/
theorem fiberLift_join :
    (rightMappingSpaceHomEquiv _ _ _ (fiberLift p x)).val =
      simplicialJoinBifunctor.map (pullback.fst _ _ ×ₘ 𝟙 Δ[0]) ≫ cone p := by
  rw [fiberLift, Equiv.apply_symm_apply]

variable {d : SimplexCategory}

/-- Restriction to the uncollapsed join computes the marked generator from
the fiber projection and the given simplex. -/
@[reassoc]
theorem fiberLift_marked (a : SSet.stdSimplex.obj d ⟶ pullback p (SSet.const x : Δ[0] ⟶ S)) :
    pushout.inl (simplicialJoinInl (SSet.stdSimplex.{u}.obj d) Δ[0])
      (SSet.stdSimplex.isTerminalObj₀.from _) ≫
      rightMappingMarkedMap _ _ (a ≫ fiberLift p x) =
    simplicialJoinBifunctor.map ((a ≫ pullback.fst _ _) ×ₘ 𝟙 Δ[0]) ≫ cone p := by
  rw [rightMappingMarkedMap, rightMappingSpaceConeEquiv, Equiv.trans_apply,
    rightMappingConeDescEquiv_inl, rightMappingSpaceHomEquiv_naturality, fiberLift_join]
  change simplicialJoinBifunctor.map (a ×ₘ 𝟙 Δ[0]) ≫ _ = _
  rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp, prod_comp, Category.id_comp]

/-- The map from the Q-realization of the strict fiber to the straightening value at x. -/
def fiberToStraightening :
    (rightMappingRealization R v).obj (pullback p (SSet.const x : Δ[0] ⟶ S)) ⟶
      realizedHom R v (atBase p x) (apex p) :=
  (rightMappingRealization R v).map (fiberLift p x) ≫ rightMappingComparison R v _ _

/-- Every generator acts by the forward Hom map of the realized marked cone. -/
@[reassoc]
theorem fiberToStraightening_generator
    (a : SSet.stdSimplex.obj d ⟶ pullback p (SSet.const x : Δ[0] ⟶ S)) :
    (rightMappingRealizationStdSimplexIso R v).inv.app d ≫
      (rightMappingRealization R v).map a ≫ fiberToStraightening R v p x =
    realizedHomMap R v (rightMappingMarkedMap _ _ (a ≫ fiberLift p x))
      (rightMappingMarkedMap_source _ _ _) (rightMappingMarkedMap_target _ _ _) := by
  rw [fiberToStraightening, ← CategoryTheory.Functor.map_comp_assoc]
  exact rightMappingComparison_ι R v _ _ _

variable (y : S _⦋0⦌)

/-- The projection from the overcategory at y. -/
abbrev sliceProjection :=
  leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ S)

/-- Evaluation of the cone over the slice, using the join adjunction. -/
abbrev evaluate :
    simplicialJoin (leftJoinExtensions (SSet.const y : Δ[0] ⟶ S)) Δ[0] ⟶ S :=
  ((simplicialJoinUnderRightAdjunction Δ[0]).counit.app
    (Under.mk (SSet.const y : Δ[0] ⟶ S))).right

theorem evaluate_inl :
    simplicialJoinInl _ Δ[0] ≫ evaluate y = sliceProjection y := by
  let Y := Under.mk (SSet.const y : Δ[0] ⟶ S)
  let adj := simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})
  have h := simplicialJoinUnderRight_homEquiv_projection (adj.counit.app Y)
  have hid : adj.homEquiv _ Y (adj.counit.app Y) = 𝟙 _ := by
    rw [← adj.homEquiv_symm_id, Equiv.apply_symm_apply]
  exact h.symm.trans ((congrArg (fun f ↦ f ≫ sliceProjection y) hid).trans (Category.id_comp _))

theorem evaluate_inr : simplicialJoinInr _ Δ[0] ≫ evaluate y = SSet.const y :=
  Under.w ((simplicialJoinUnderRightAdjunction Δ[0]).counit.app
    (Under.mk (SSet.const y : Δ[0] ⟶ S)))

/-- Evaluation on the attached cone and identity on the base. -/
def project : relativeRightCone (sliceProjection y) ⟶ S :=
  pushout.desc (evaluate y) (𝟙 _) ((evaluate_inl y).trans (Category.comp_id _).symm)

@[reassoc]
theorem base_project : base (sliceProjection y) ≫ project y = 𝟙 S :=
  pushout.inr_desc _ _ _

@[reassoc]
theorem cone_project : cone (sliceProjection y) ≫ project y = evaluate y :=
  pushout.inl_desc _ _ _

theorem project_atBase :
    (project y).app (op ⦋0⦌) (atBase (sliceProjection y) x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (base_project y) _) x

theorem project_apex : (project y).app (op ⦋0⦌) (apex (sliceProjection y)) = y := by
  rw [apex, ← SSet.yonedaEquiv_comp, Category.assoc, cone_project, evaluate_inr,
    SSet.yonedaEquiv_const]

/-- Lifting the fiber and projecting it back is the identity on right mapping spaces. -/
theorem fiberLift_project :
    fiberLift (sliceProjection y) x ≫ rightMappingSpaceMapTo (project y) _ _
      (project_atBase x y) (project_apex y) = 𝟙 (rightMappingSpace x y) := by
  apply (rightMappingSpaceHomEquiv _ x y).injective
  apply Subtype.ext
  rw [rightMappingSpaceMapTo_homEquiv, fiberLift_join, Category.assoc, cone_project]
  let Y := Under.mk (SSet.const y : Δ[0] ⟶ S)
  let adj := simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})
  let a : rightMappingSpace x y ⟶ leftJoinExtensions Y.hom :=
    pullback.fst (sliceProjection y) (SSet.const x : Δ[0] ⟶ S)
  change ((simplicialJoinUnderRight Δ[0]).map a).right ≫ (adj.counit.app Y).right =
    ((adj.homEquiv _ Y).symm (𝟙 _ ≫ a)).right
  erw [Category.id_comp, adj.homEquiv_symm_apply]
  rfl

/-- Projection induces the second factor on the actual enriched Hom out of x. -/
def fromStraightening :
    realizedHom R v (atBase (sliceProjection y) x) (apex (sliceProjection y)) ⟶
      realizedHom R v x y :=
  realizedHomMap R v (project y) (project_atBase x y) (project_apex y)

end Straightening

open Straightening

/-- Naturality of the comparison with prescribed images for both endpoints. -/
@[reassoc]
theorem rightMappingComparison_naturality_to {S' : SSet.{u}} (f : S ⟶ S') (x y : S _⦋0⦌)
    {x' y' : S' _⦋0⦌} (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y') :
    (rightMappingRealization R v).map (rightMappingSpaceMapTo f x y hx hy) ≫
      rightMappingComparison R v x' y' =
      rightMappingComparison R v x y ≫ realizedHomMap R v f hx hy := by
  subst x' y'
  have he : rightMappingSpaceMapTo f x y rfl rfl = rightMappingSpaceMap f x y := by
    apply (rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [← Category.id_comp (rightMappingSpaceMapTo f x y rfl rfl),
      ← Category.id_comp (rightMappingSpaceMap f x y), rightMappingSpaceMapTo_homEquiv,
      rightMappingSpaceMap_homEquiv]
  rw [he]
  exact rightMappingComparison_naturality R v f x y

/-- The two factors compose to the prescribed right mapping comparison. -/
theorem rightMappingComparison_factor (x y : S _⦋0⦌) :
    fiberToStraightening R v (sliceProjection y) x ≫ fromStraightening R v x y =
      rightMappingComparison R v x y := by
  rw [fiberToStraightening, fromStraightening, Category.assoc,
    ← rightMappingComparison_naturality_to, ← CategoryTheory.Functor.map_comp_assoc,
    fiberLift_project]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

end
end LeanFormalizations.Quasicategories
