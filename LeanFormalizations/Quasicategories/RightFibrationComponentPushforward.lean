module

public import LeanFormalizations.Quasicategories.RightFibrationComponentLocalization
public import LeanFormalizations.Quasicategories.OneSidedFactorizations
import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
import all LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLifts

/-!
# Postcomposition on the ordinary localization of right fibrations

For the pushforward in the direction of Cisinski 4.4.8, replace the strict
postcomposition by a right fibration. Precomposition with the replacement
unit induces a bijection on components of mapping spaces into right fibrations.
This computes the adjunction on representatives, without requiring a map of
bases to preserve either anodyne class. Comparison with the contravariant
model structure is a separate step.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty SSet
open CartesianMonoidalCategory (fst)
open scoped Simplicial MonoidalClosed

universe u

namespace LeanFormalizations.Quasicategories.RightFibrationCategory

open SimplicialComponents
open scoped SectionEnrichedSlice

noncomputable section

variable {A S : SSet.{u}}

private theorem restrict_injective {D : Over S} {Y Z : RightFibrationCategory S}
    (i : D ⟶ Y.obj) (hi : rightAnodyneExtensions i.left) (f g : Y ⟶ Z)
    (h : SectionEnrichedSlice.HomotopicOver (i ≫ f.hom) (i ≫ g.hom)) :
    (projection _).map f = (projection _).map g := by
  have hrlp : (monomorphisms SSet.{u}).rlp (eHomWhiskerRight SSet i Z.obj) := by
    let q := Functor.PullbackObjObj.ofHasPullback internalHom i.left Z.obj.hom
    obtain ⟨_, _, _, hs⟩ := isPullback_sectionSpaceRestriction i.left Z.obj.hom Y.obj.hom q
    rw [SectionEnrichedSlice.whiskerRight]
    change (monomorphisms SSet.{u}).rlp
      (sectionSpaceRestriction i.left Z.obj.hom Y.obj.hom ≫
        eqToHom (congrArg (sectionSpace Z.obj.hom) i.w))
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      ((monomorphisms SSet.{u}).rlp.of_isPullback hs
        (rlp_monomorphisms_internalHomComparison_of_rightAnodyne hi Z.property q))
      (rlp_of_isIso _ _)
  have he (u : Y.obj ⟶ Z.obj) :
      mapπ₀ (eHomWhiskerRight SSet i Z.obj) (π₀.mk (SectionEnrichedSlice.mapVertex u)) =
        π₀.mk (SectionEnrichedSlice.mapVertex (i ≫ u)) := by
    have e : eHomEquiv SSet u ≫ eHomWhiskerRight SSet i Z.obj = eHomEquiv SSet (i ≫ u) := by
      rw [eHomWhiskerRight, eHomEquiv_comp, leftUnitor_inv_comp_tensorHom_assoc]
    exact congrArg (fun k ↦ π₀.mk ((D ⟶[SSet] Z.obj).unitHomEquiv k)) e
  apply (projection_map_eq_iff f g).2
  apply (SectionEnrichedSlice.component_eq_iff_homotopicOver _ _ Z.property).1
  apply (SimplicialCategoryGenerators.bijective_mapπ₀
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hrlp)).1
  refine (he f.hom).trans (Eq.trans ?_ (he g.hom).symm)
  exact (SectionEnrichedSlice.component_eq_iff_homotopicOver _ _ Z.property).2 h

variable (p : A ⟶ S) {F : RightFibrationCategory A} {Y Z : RightFibrationCategory S}

private theorem untranspose_homotopy {a b : F.obj ⟶ (Over.pullback p).obj Z.obj}
    (h : SectionEnrichedSlice.HomotopicOver a b) :
    SectionEnrichedSlice.HomotopicOver ((Over.mapPullbackAdj p).homEquiv F.obj Z.obj |>.symm a)
      ((Over.mapPullbackAdj p).homEquiv F.obj Z.obj |>.symm b) := by
  obtain ⟨H, hH⟩ := h
  let k := pullback.fst Z.obj.hom p
  refine ⟨{
    h := H.h ≫ k
    h₀ := ?_
    h₁ := ?_
    rel := by ext n x; exact x.1.property.elim }, ?_⟩
  · rw [← Category.assoc, H.h₀]
    rfl
  · rw [← Category.assoc, H.h₁]
    rfl
  · change (H.h ≫ pullback.fst Z.obj.hom p) ≫ Z.obj.hom =
      fst F.obj.left Δ[1] ≫ F.obj.hom ≫ p
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ p) hH |>.trans (Category.assoc _ _ _)

/-- The strict transpose of a postcomposition unit. -/
@[expose] def pushforwardTranspose (i : (Over.map p).obj F.obj ⟶ Y.obj) :
    F ⟶ (pullbackOrdinary p).obj Y :=
  ⟨(Over.mapPullbackAdj p).homEquiv F.obj Y.obj i⟩

private theorem transpose_projection (i : (Over.map p).obj F.obj ⟶ Y.obj) (f : Y ⟶ Z) :
    (projection _).map (pushforwardTranspose p (F := F) (Y := Y) i) ≫
      (componentFunctor (pullbackFunctor p)).map ((projection _).map f) =
      (projection _).map (pushforwardTranspose p (F := F) (Y := Z) (i ≫ f.hom)) := by
  erw [pullbackComponents_map_projection f p, ← Functor.map_comp]
  apply congrArg ((projection (RightFibrationCategory A)).map)
  exact InducedCategory.hom_ext ((Over.mapPullbackAdj p).homEquiv_naturality_right i f.hom).symm

/-- The transpose of any right-anodyne replacement unit is universal on components.
The lift used for surjectivity need not be chosen functorially. -/
theorem bijective_pushforwardTranspose (i : (Over.map p).obj F.obj ⟶ Y.obj)
    (hi : rightAnodyneExtensions i.left) (Z : RightFibrationCategory S) :
    Function.Bijective (fun f : (projection _).obj Y ⟶ (projection _).obj Z ↦
      (projection _).map (pushforwardTranspose p (F := F) (Y := Y) i) ≫
        (componentFunctor (pullbackFunctor p)).map f) := by
  constructor
  · intro f g h
    obtain ⟨f, rfl⟩ := (projection (RightFibrationCategory S)).map_surjective f
    obtain ⟨g, rfl⟩ := (projection (RightFibrationCategory S)).map_surjective g
    have h := (transpose_projection p (F := F) i f).symm.trans
      (h.trans (transpose_projection p (F := F) i g))
    apply restrict_injective i hi
    have h' := untranspose_homotopy p (F := F) (Z := Z) ((projection_map_eq_iff _ _).1 h)
    simpa only [pushforwardTranspose, Equiv.symm_apply_apply] using h'
  · intro g
    obtain ⟨g, rfl⟩ := (projection (RightFibrationCategory A)).map_surjective
      (show (projection _).obj F ⟶ (projection _).obj ((pullbackOrdinary p).obj Z) from g)
    let a := ((Over.mapPullbackAdj p).homEquiv F.obj Z.obj).symm g.hom
    have sq : CommSq a.left i.left Z.obj.hom Y.obj.hom := ⟨a.w.trans i.w.symm⟩
    have : sq.HasLift := (hi _ Z.property).sq_hasLift sq
    let f : Y ⟶ Z := ⟨Over.homMk sq.lift sq.fac_right⟩
    have hf : i ≫ f.hom = a := Over.OverMorphism.ext sq.fac_left
    refine ⟨(projection _).map f, ?_⟩
    refine (transpose_projection p (F := F) i f).trans ?_
    rw [hf]
    exact congrArg ((projection (RightFibrationCategory A)).map)
      (InducedCategory.hom_ext (((Over.mapPullbackAdj p).homEquiv F.obj Z.obj).apply_symm_apply _))

variable (F : RightFibrationCategory A)

/-- Right-fibrant replacement of the strict postcomposition. -/
def pushforwardObject : RightFibrationCategory S :=
  let L := factorizationData rightAnodyneExtensions rightFibrations ((Over.map p).obj F.obj).hom
  ⟨Over.mk L.p, L.hp⟩

/-- The map from the actual postcomposition to its replacement. -/
def pushforwardUnit : (Over.map p).obj F.obj ⟶ (pushforwardObject p F).obj :=
  let L := factorizationData rightAnodyneExtensions rightFibrations ((Over.map p).obj F.obj).hom
  Over.homMk L.i L.fac

theorem rightAnodyne_pushforwardUnit : rightAnodyneExtensions (pushforwardUnit p F).left :=
  (factorizationData rightAnodyneExtensions rightFibrations ((Over.map p).obj F.obj).hom).hi

/-- Representability of morphisms into a restricted right fibration, on components. -/
def pushforwardEquiv (X : ComponentCategory (RightFibrationCategory A))
    (Y : ComponentCategory (RightFibrationCategory S)) :
    ((projection _).obj (pushforwardObject p X) ⟶ Y) ≃
      (X ⟶ (componentFunctor (pullbackFunctor p)).obj Y) :=
  Equiv.ofBijective _
    (bijective_pushforwardTranspose p (F := X) (Y := pushforwardObject p X)
      (pushforwardUnit p X) (rightAnodyne_pushforwardUnit p X) Y)

theorem pushforwardEquiv_naturality (X : ComponentCategory (RightFibrationCategory A))
    (Y Z : ComponentCategory (RightFibrationCategory S))
    (g : Y ⟶ Z) (f : (projection _).obj (pushforwardObject p X) ⟶ Y) :
    pushforwardEquiv p X Z (f ≫ g) =
      pushforwardEquiv p X Y f ≫ (componentFunctor (pullbackFunctor p)).map g := by
  let G := componentFunctor (pullbackFunctor p)
  let i := pushforwardTranspose p (F := X) (Y := pushforwardObject p X) (pushforwardUnit p X)
  change (projection _).map i ≫ G.map (f ≫ g) =
    ((projection _).map i ≫ G.map f) ≫ G.map g
  erw [G.map_comp, Category.assoc]
  rfl

/-- Pushforward by postcomposition and right-fibrant replacement, on components. -/
@[expose] def pushforwardComponents :
    ComponentCategory (RightFibrationCategory A) ⥤ ComponentCategory (RightFibrationCategory S) :=
  Adjunction.leftAdjointOfEquiv (G := componentFunctor (pullbackFunctor p))
    (F_obj := fun X ↦ (projection _).obj (pushforwardObject p X))
    (pushforwardEquiv p) (pushforwardEquiv_naturality p)

/-- Postcomposition with replacement is left adjoint to restriction on RFib components. -/
def pushforwardComponentsAdjunction :
    pushforwardComponents p ⊣ componentFunctor (pullbackFunctor p) :=
  Adjunction.adjunctionOfEquivLeft (G := componentFunctor (pullbackFunctor p))
    (F_obj := fun X ↦ (projection _).obj (pushforwardObject p X))
    (pushforwardEquiv p) (pushforwardEquiv_naturality p)

/-- The adjunction unit is the class of the transpose of the replacement map. -/
theorem pushforwardComponentsAdjunction_unit :
    (pushforwardComponentsAdjunction p).unit.app ((projection _).obj F) =
      (projection _).map (pushforwardTranspose p (F := F) (Y := pushforwardObject p F)
        (pushforwardUnit p F)) := by
  let G := componentFunctor (pullbackFunctor p)
  let i := pushforwardTranspose p (F := F) (Y := pushforwardObject p F) (pushforwardUnit p F)
  change (projection _).map i ≫ G.map (𝟙 ((projection _).obj (pushforwardObject p F))) =
    (projection _).map i
  erw [G.map_id, Category.comp_id]

/-- On a representative, first precompose with the replacement unit and then transpose
in the actual slice adjunction. -/
theorem pushforwardComponentsAdjunction_homEquiv (Z : RightFibrationCategory S)
    (f : pushforwardObject p F ⟶ Z) :
    (pushforwardComponentsAdjunction p).homEquiv ((projection _).obj F)
        ((projection _).obj Z) ((projection (RightFibrationCategory S)).map f) =
      (projection _).map (pushforwardTranspose p (F := F) (Y := Z)
        (pushforwardUnit p F ≫ f.hom)) := by
  erw [(pushforwardComponentsAdjunction p).homEquiv_unit, pushforwardComponentsAdjunction_unit]
  exact transpose_projection p (F := F) (pushforwardUnit p F) f

/-- Any strict extension of the inverse slice transpose represents the inverse
hom-set correspondence. Thus its class is independent of the choice of extension. -/
theorem pushforwardComponentsAdjunction_homEquiv_symm (Z : RightFibrationCategory S)
    (g : F ⟶ (pullbackOrdinary p).obj Z) (f : pushforwardObject p F ⟶ Z)
    (hf : pushforwardUnit p F ≫ f.hom =
      ((Over.mapPullbackAdj p).homEquiv F.obj Z.obj).symm g.hom) :
    ((pushforwardComponentsAdjunction p).homEquiv ((projection _).obj F)
        ((projection _).obj Z)).symm ((projection _).map g) = (projection _).map f := by
  apply (pushforwardComponentsAdjunction p).homEquiv ((projection _).obj F)
    ((projection _).obj Z) |>.injective
  erw [Equiv.apply_symm_apply, pushforwardComponentsAdjunction_homEquiv, hf]
  exact congrArg ((projection (RightFibrationCategory A)).map)
    (InducedCategory.hom_ext (((Over.mapPullbackAdj p).homEquiv F.obj Z.obj).apply_symm_apply _).symm)

theorem pullbackComponents_isRightAdjoint :
    (componentFunctor (pullbackFunctor p)).IsRightAdjoint :=
  (pushforwardComponentsAdjunction p).isRightAdjoint

end

end LeanFormalizations.Quasicategories.RightFibrationCategory
