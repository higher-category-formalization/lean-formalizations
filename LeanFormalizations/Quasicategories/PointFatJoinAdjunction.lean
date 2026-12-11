module

public import LeanFormalizations.Quasicategories.FixedSourceArrows
public import LeanFormalizations.Quasicategories.PointFatJoinComparison
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The fat point join adjunction

The fat point join under its distinguished point represents cylinders with prescribed
source. Its right adjoint takes the strict source fiber of the arrow simplicial set.
See HTT Definition 4.2.1.1 and Proposition 4.2.1.2.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped Simplicial

universe u v w

namespace LeanFormalizations.Quasicategories

noncomputable section

/-- The actual fat point join, regarded as an object under its distinguished point. -/
@[expose, reducible]
def pointFatJoinUnderLeft : SSet.{u} ⥤ Under (Δ[0] : SSet.{u}) where
  obj T := Under.mk (pointFatJoinPoint T)
  map f := Under.homMk (pointFatJoinMap f) (pointFatJoinMap_onPoint f)
  map_id T := by
    ext : 1
    change pointFatJoinMap (𝟙 T) = 𝟙 (pointFatJoin T)
    apply pushout.hom_ext
    · change pointFatJoinCylinder T ≫ pointFatJoinMap (𝟙 T) = pointFatJoinCylinder T ≫ 𝟙 _
      rw [pointFatJoinMap_onCylinder, whiskerLeft_id, Category.id_comp, Category.comp_id]
    · change pointFatJoinPoint T ≫ pointFatJoinMap (𝟙 T) = pointFatJoinPoint T ≫ 𝟙 _
      rw [pointFatJoinMap_onPoint, Category.comp_id]
  map_comp {T U V} f g := by
    ext : 1
    change pointFatJoinMap (f ≫ g) = pointFatJoinMap f ≫ pointFatJoinMap g
    apply pushout.hom_ext
    · change pointFatJoinCylinder T ≫ pointFatJoinMap (f ≫ g) =
          pointFatJoinCylinder T ≫ pointFatJoinMap f ≫ pointFatJoinMap g
      rw [pointFatJoinMap_onCylinder, pointFatJoinMap_onCylinder_assoc, pointFatJoinMap_onCylinder,
        whiskerLeft_comp, Category.assoc]
    · change pointFatJoinPoint T ≫ pointFatJoinMap (f ≫ g) =
          pointFatJoinPoint T ≫ pointFatJoinMap f ≫ pointFatJoinMap g
      rw [pointFatJoinMap_onPoint, pointFatJoinMap_onPoint_assoc, pointFatJoinMap_onPoint]

/-- The pointing map is constant at the vertex it represents. -/
theorem pointHom_eq_const (X : Under (Δ[0] : SSet.{u})) :
    X.hom = SSet.const (SSet.yonedaEquiv X.hom) := by
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private theorem comp_pointHom_eq_const {T : SSet.{u}} (p : T ⟶ Δ[0])
    (X : Under (Δ[0] : SSet.{u})) :
    p ≫ X.hom = SSet.const (SSet.yonedaEquiv X.hom) :=
  (congrArg (p ≫ ·) (pointHom_eq_const X)).trans (SSet.comp_const _ _)

private def postcomposeSourceFixedCylinder {T : SSet.{u}}
    {X Y : Under (Δ[0] : SSet.{u})} (g : X ⟶ Y)
    (c : {c : (Δ[1] : SSet.{u}) ⊗ T ⟶ X.right //
      leftCylinderEndpoint 0 T ≫ c = SSet.const (SSet.yonedaEquiv X.hom)}) :
    {c : (Δ[1] : SSet.{u}) ⊗ T ⟶ Y.right //
      leftCylinderEndpoint 0 T ≫ c = SSet.const (SSet.yonedaEquiv Y.hom)} :=
  ⟨c.val ≫ g.right, by
    rw [← Category.assoc, c.property]
    let p := SSet.stdSimplex.isTerminalObj₀.from T
    calc
      _ = (p ≫ X.hom) ≫ g.right := congrArg (· ≫ g.right) (comp_pointHom_eq_const p X).symm
      _ = p ≫ Y.hom := by rw [Category.assoc, Under.w]
      _ = _ := comp_pointHom_eq_const p Y⟩

/-- A pointed map induces a map of the actual fixed-source arrow simplicial sets. -/
def fixedSourceArrowsMap {X Y : Under (Δ[0] : SSet.{u})} (g : X ⟶ Y) :
    fixedSourceArrows (SSet.yonedaEquiv X.hom) ⟶ fixedSourceArrows (SSet.yonedaEquiv Y.hom) :=
  (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv Y.hom)).symm
    (postcomposeSourceFixedCylinder g (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv X.hom) (𝟙 _)))

/-- The actual cylinders of a pointed map are obtained by postcomposition. -/
theorem fixedSourceArrowsMap_onCylinder {T : SSet.{u}}
    {X Y : Under (Δ[0] : SSet.{u})} (g : X ⟶ Y)
    (a : T ⟶ fixedSourceArrows (SSet.yonedaEquiv X.hom)) :
    (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv Y.hom) (a ≫ fixedSourceArrowsMap g)).val =
      (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv X.hom) a).val ≫ g.right := by
  have h : (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv Y.hom) (fixedSourceArrowsMap g)).val =
      (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv X.hom) (𝟙 _)).val ≫ g.right :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ (postcomposeSourceFixedCylinder g _))
  rw [fixedSourceArrowsHomEquiv_naturality, h, ← Category.assoc,
    ← fixedSourceArrowsHomEquiv_naturality, Category.comp_id]

/-- A pointed simplicial set gives the actual strict source fiber at its specified vertex. -/
@[expose, reducible]
def fixedSourceArrowsFunctor : Under (Δ[0] : SSet.{u}) ⥤ SSet.{u} where
  obj X := fixedSourceArrows (SSet.yonedaEquiv X.hom)
  map g := fixedSourceArrowsMap g
  map_id X := by
    apply (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv X.hom)).injective
    apply Subtype.ext
    simpa only [Category.id_comp, Under.id_right, Category.comp_id] using
      fixedSourceArrowsMap_onCylinder (𝟙 X) (𝟙 _)
  map_comp {X Y Z} g h := by
    apply (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv Z.hom)).injective
    apply Subtype.ext
    have h₁ := fixedSourceArrowsMap_onCylinder (g ≫ h) (𝟙 _)
    have h₂ := fixedSourceArrowsMap_onCylinder h (fixedSourceArrowsMap g)
    have h₃ := fixedSourceArrowsMap_onCylinder g (𝟙 _)
    rw [Category.id_comp] at h₁ h₃
    rw [h₁, h₂, h₃, Under.comp_right, Category.assoc]

private def pointFatJoinCylinderHomEquiv (T : SSet.{u}) (X : Under (Δ[0] : SSet.{u})) :
    (pointFatJoinUnderLeft.obj T ⟶ X) ≃
      {c : (Δ[1] : SSet.{u}) ⊗ T ⟶ X.right //
        leftCylinderEndpoint 0 T ≫ c = SSet.const (SSet.yonedaEquiv X.hom)} where
  toFun a := ⟨pointFatJoinCylinder T ≫ a.right, by
    rw [← Category.assoc, show leftCylinderEndpoint 0 T ≫ pointFatJoinCylinder T =
      SSet.stdSimplex.isTerminalObj₀.from T ≫ pointFatJoinPoint T from pushout.condition,
      Category.assoc, show pointFatJoinPoint T ≫ a.right = X.hom from Under.w a,
      comp_pointHom_eq_const]⟩
  invFun f := Under.homMk (pushout.desc f.val X.hom
    (f.property.trans (comp_pointHom_eq_const _ X).symm))
      (pushout.inr_desc _ _ _)
  left_inv a := by
    ext : 1
    apply pushout.hom_ext
    · exact pushout.inl_desc _ _ _
    · exact (pushout.inr_desc _ _ _).trans (Under.w a).symm
  right_inv f := Subtype.ext (pushout.inl_desc _ _ _)

/-- Maps under the distinguished point correspond to maps to the actual fixed-source arrows. -/
def pointFatJoinUnderHomEquiv (T : SSet.{u}) (X : Under (Δ[0] : SSet.{u})) :
    (pointFatJoinUnderLeft.obj T ⟶ X) ≃ (T ⟶ fixedSourceArrowsFunctor.obj X) :=
  (pointFatJoinCylinderHomEquiv T X).trans
    (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv X.hom)).symm

/-- The representing equivalence restricts a pointed map to its actual cylinder. -/
theorem pointFatJoinUnderHomEquiv_onCylinder {T : SSet.{u}} {X : Under (Δ[0] : SSet.{u})}
    (a : pointFatJoinUnderLeft.obj T ⟶ X) :
    (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv X.hom) (pointFatJoinUnderHomEquiv T X a)).val =
      pointFatJoinCylinder T ≫ a.right :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ (pointFatJoinCylinderHomEquiv T X a))

/-- The fat point join is left adjoint to the actual fixed-source arrow functor. -/
def pointFatJoinUnderAdjunction : pointFatJoinUnderLeft.{u} ⊣ fixedSourceArrowsFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := pointFatJoinUnderHomEquiv
      homEquiv_naturality_left_symm := fun {T U X} f g ↦ by
        apply (pointFatJoinUnderHomEquiv T X).injective
        rw [Equiv.apply_symm_apply]
        apply (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv X.hom)).injective
        apply Subtype.ext
        rw [fixedSourceArrowsHomEquiv_naturality, pointFatJoinUnderHomEquiv_onCylinder]
        change ((Δ[1] : SSet.{u}) ◁ f) ≫
          (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv X.hom) g).val =
            pointFatJoinCylinder T ≫ pointFatJoinMap f ≫
              ((pointFatJoinUnderHomEquiv U X).symm g).right
        rw [pointFatJoinMap_onCylinder_assoc, ← pointFatJoinUnderHomEquiv_onCylinder,
          Equiv.apply_symm_apply]
      homEquiv_naturality_right := fun {T X Y} a g ↦ by
        apply (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv Y.hom)).injective
        apply Subtype.ext
        rw [pointFatJoinUnderHomEquiv_onCylinder, Under.comp_right]
        change pointFatJoinCylinder T ≫ a.right ≫ g.right =
          (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv Y.hom)
            (pointFatJoinUnderHomEquiv T X a ≫ fixedSourceArrowsMap g)).val
        rw [fixedSourceArrowsMap_onCylinder, pointFatJoinUnderHomEquiv_onCylinder, Category.assoc] }

/-- The adjunction's hom equivalence is the actual fixed-source cylinder correspondence. -/
theorem pointFatJoinUnderAdjunction_homEquiv :
    pointFatJoinUnderAdjunction.{u}.homEquiv = pointFatJoinUnderHomEquiv.{u} := by
  unfold pointFatJoinUnderAdjunction
  exact Adjunction.mkOfHomEquiv_homEquiv _

/-- The actual fat point join preserves colimits under its distinguished point. -/
theorem pointFatJoinUnderLeft_preservesColimits :
    PreservesColimitsOfSize.{v, w} pointFatJoinUnderLeft.{u} :=
  pointFatJoinUnderAdjunction.leftAdjoint_preservesColimits

end

end LeanFormalizations.Quasicategories
