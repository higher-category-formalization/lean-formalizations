module

public import LeanFormalizations.Quasicategories.StraighteningFactor
public import LeanFormalizations.Quasicategories.PointOvercategoryYoneda

/-!
# The straightening triangle of the identity in a slice

For a map over S, the induced map of relative cones preserves the base and
the apex. On the realized Homs this gives the map of straightening values
at x. For the identity vertex of the slice at y, the triangle in the
[proof of HTT 2.2.4.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L843-L853)
commutes because the counit evaluates the cone on the identity to the
constant diagram at y. Only the right anodyneness assertion needs S to
be a quasicategory. Invertibility of the bottom arrow is a separate step.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories.Straightening
open RightMappingComparison
attribute [local instance] enrichedFunctorCategory

noncomputable section

variable {S T U V : SSet.{u}} {p : T ⟶ S} {q : U ⟶ S} {r : V ⟶ S}
variable (R : SSet.{u} ⥤ SCat.{u}) (v : R ⋙ objects ≅ vertices)
variable (x : S _⦋0⦌) (i : T ⟶ U) (hi : i ≫ q = p) (j : U ⟶ V) (hj : j ≫ r = q)

/-- Apply a map over the base to the attached cone, fixing S. -/
def relativeRightConeMap : relativeRightCone p ⟶ relativeRightCone q :=
  pushout.desc (simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[0]) ≫ cone q) (base q) (by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, cone,
      pushout.condition, ← Category.assoc, hi])

@[reassoc]
theorem cone_map :
    cone p ≫ relativeRightConeMap i hi =
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[0]) ≫ cone q :=
  pushout.inl_desc _ _ _

@[reassoc]
theorem base_map : base p ≫ relativeRightConeMap i hi = base q :=
  pushout.inr_desc _ _ _

theorem relativeRightConeMap_id (p : T ⟶ S) :
    relativeRightConeMap (𝟙 T) (Category.id_comp p) = 𝟙 _ := by
  apply pushout.hom_ext
  · rw [cone_map, Category.comp_id]
    exact (congrArg (· ≫ _) (simplicialJoinBifunctor.map_id _)).trans (Category.id_comp _)
  · rw [base_map, Category.comp_id]

theorem relativeRightConeMap_comp :
    relativeRightConeMap i hi ≫ relativeRightConeMap j hj =
      relativeRightConeMap (i ≫ j) (by rw [Category.assoc, hj, hi]) := by
  apply pushout.hom_ext
  · rw [cone_map_assoc, cone_map, cone_map, ← Category.assoc,
      ← simplicialJoinBifunctor.map_comp, prod_comp, Category.id_comp]
  · rw [base_map_assoc, base_map, base_map]

theorem map_atBase :
    (relativeRightConeMap i hi).app (op ⦋0⦌) (atBase p x) = atBase q x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (base_map i hi) _) x

theorem map_apex : (relativeRightConeMap i hi).app (op ⦋0⦌) (apex p) = apex q := by
  rw [apex, ← SSet.yonedaEquiv_comp, Category.assoc, cone_map,
    ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

/-- The induced simplicial map of straightening values at x. -/
def straighteningValueMap :
    realizedHom R v (atBase p x) (apex p) ⟶ realizedHom R v (atBase q x) (apex q) :=
  realizedHomMap R v (relativeRightConeMap i hi) (map_atBase x i hi) (map_apex i hi)

theorem straighteningValueMap_id (p : T ⟶ S) :
    straighteningValueMap R v x (𝟙 T) (Category.id_comp p) = 𝟙 _ :=
  realizedHomMap_id R v (relativeRightConeMap_id p) _ _

theorem straighteningValueMap_comp :
    straighteningValueMap R v x i hi ≫ straighteningValueMap R v x j hj =
      straighteningValueMap R v x (i ≫ j) (by rw [Category.assoc, hj, hi]) :=
  realizedHomMap_comp R v (relativeRightConeMap_comp i hi j hj) _ _ _ _ _ _

variable (y : S _⦋0⦌)

/-- The domain of the bottom arrow in the triangle is straightening at this point map. -/
abbrev pointMap : (Δ[0] : SSet.{u}) ⟶ S := SSet.const y

/-- The actual identity of y, viewed as a point of the slice. -/
abbrev identityInclusion : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions (pointMap y) :=
  SSet.const (pointOvercategoryIdentity y)

theorem identityInclusion_rightAnodyne [S.Quasicategory] :
    rightAnodyneExtensions (identityInclusion y) :=
  (isFinal_pointOvercategoryIdentity y).rightAnodyneExtensions_point

/-- The counit on the entire joined pair of points is the degenerate edge of y. -/
theorem identityInclusion_evaluate :
    simplicialJoinBifunctor.map (identityInclusion y ×ₘ 𝟙 Δ[0]) ≫ evaluate y = SSet.const y := by
  let Y := Under.mk (pointMap y)
  let adj := simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})
  have hid : adj.homEquiv _ Y (adj.counit.app Y) = 𝟙 _ := by
    rw [← adj.homEquiv_symm_id, Equiv.apply_symm_apply]
  have h := simplicialJoinUnderRight_homEquiv_app_right (adj.counit.app Y) (op ⦋0⦌)
    (pointOvercategoryIdentity y)
  erw [hid, SSet.yonedaEquiv_symm_zero] at h
  exact h.symm.trans (pointOvercategoryIdentity_right y)

/-- Collapse the cone attached at y back to y, leaving the base fixed. -/
def pointConeCollapse : relativeRightCone (pointMap y) ⟶ S :=
  pushout.desc (SSet.const y) (𝟙 S) (by rw [SSet.comp_const, Category.comp_id])

@[reassoc]
theorem base_pointConeCollapse : base (pointMap y) ≫ pointConeCollapse y = 𝟙 S :=
  pushout.inr_desc _ _ _

@[reassoc]
theorem cone_pointConeCollapse : cone (pointMap y) ≫ pointConeCollapse y = SSet.const y :=
  pushout.inl_desc _ _ _

theorem pointConeCollapse_atBase :
    (pointConeCollapse y).app (op ⦋0⦌) (atBase (pointMap y) x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (base_pointConeCollapse y) _) x

theorem pointConeCollapse_apex : (pointConeCollapse y).app (op ⦋0⦌) (apex (pointMap y)) = y := by
  rw [apex, ← SSet.yonedaEquiv_comp, Category.assoc, cone_pointConeCollapse,
    SSet.comp_const, SSet.yonedaEquiv_const]

/-- The triangle before passing to realized Homs. -/
theorem identityInclusion_project :
    relativeRightConeMap (identityInclusion y) (pointOvercategoryIdentity_comp_projection y) ≫
      project y = pointConeCollapse y := by
  apply pushout.hom_ext
  · rw [cone_map_assoc, cone_project, identityInclusion_evaluate, cone_pointConeCollapse]
  · rw [base_map_assoc, base_project, base_pointConeCollapse]

/-- The diagonal g, induced by the identity point over y. -/
def pointToSliceStraightening :
    realizedHom R v (atBase (pointMap y) x) (apex (pointMap y)) ⟶
      realizedHom R v (atBase (sliceProjection y) x) (apex (sliceProjection y)) :=
  straighteningValueMap R v x (identityInclusion y) (pointOvercategoryIdentity_comp_projection y)

/-- The bottom arrow h, induced independently by the point-cone collapse. -/
def pointToRealizedHom :
    realizedHom R v (atBase (pointMap y) x) (apex (pointMap y)) ⟶ realizedHom R v x y :=
  realizedHomMap R v (pointConeCollapse y) (pointConeCollapse_atBase x y) (pointConeCollapse_apex y)

/-- The triangle in the proof of HTT 2.2.4.1 commutes at the source x. -/
@[reassoc]
theorem straighteningTriangle :
    pointToSliceStraightening R v x y ≫ fromStraightening R v x y = pointToRealizedHom R v x y :=
  realizedHomMap_comp R v (identityInclusion_project y)
    (map_atBase x (identityInclusion y) (pointOvercategoryIdentity_comp_projection y))
    (map_apex (identityInclusion y) (pointOvercategoryIdentity_comp_projection y))
    (project_atBase x y) (project_apex y) (pointConeCollapse_atBase x y) (pointConeCollapse_apex y)

end
end LeanFormalizations.Quasicategories.Straightening
