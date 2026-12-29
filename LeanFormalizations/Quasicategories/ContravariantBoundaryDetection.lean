module

public import LeanFormalizations.Quasicategories.ContravariantRecognition
public import LeanFormalizations.CategoryTheory.FilteredColimitSmallObject
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Detecting contravariant equivalences by boundary lifts

For [Cisinski 4.1.5](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=154),
30 July 2026, replace the target over the original base and factor the composite
into a right anodyne map and a right fibration. The right factor is inverted
by the slice component functor precisely when it lifts against all simplicial
boundary inclusions. Both operations preserve filtered colimits.
-/

public section

open CategoryTheory Limits MorphismProperty SmallObject
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.RightFibrationCategory.Contravariant

noncomputable section

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

private theorem hornDomain {A B : SSet.{u}} {f : A ⟶ B} (h : rightHornInclusions f) :
    IsFinitelyPresentable.{u} A := by
  cases h
  infer_instance

private theorem hornCodomain {A B : SSet.{u}} {f : A ⟶ B} (h : rightHornInclusions f) :
    IsFinitelyPresentable.{u} B := by
  cases h
  infer_instance

-- Use the same inclusion in the ordinary horn family as OneSidedFactorizations.
private theorem horn_mem_J {A B : SSet.{u}} {f : A ⟶ B} (h : rightHornInclusions f) :
    SSet.modelCategoryQuillen.J f := by
  obtain ⟨i, _⟩ := h
  exact SSet.modelCategoryQuillen.horn_ι_mem_J _ i

local instance : rightHornInclusions.{u}.IsCardinalForSmallObjectArgument Cardinal.aleph0.{u} where
  isSmall := by
    let k : rightHornInclusions.{u}.toSet → SSet.modelCategoryQuillen.J.toSet :=
      fun a ↦ ⟨a.val, horn_mem_J a.property⟩
    exact ⟨small_of_injective (f := k) (fun _ _ h ↦
      Subtype.ext (congrArg (fun a : SSet.modelCategoryQuillen.J.toSet ↦ a.val) h))⟩
  preservesColimit _ h _ _ := by
    have := hornDomain h
    infer_instance

/-- The right-horn factorization at the first infinite cardinal. -/
def rightHornFactorization :
    FunctorialFactorizationData rightAnodyneExtensions.{u} rightFibrations :=
  SmallObject.functorialFactorizationData rightHornInclusions Cardinal.aleph0.{u}

/-- Its middle-object functor preserves filtered colimits of arrows. -/
theorem preservesColimitsOfShape_rightHornFactorization
    {J : Type u} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J rightHornFactorization.{u}.Z := by
  have : PreservesColimitsOfShape J (SmallObject.iteration rightHornInclusions.{u} Cardinal.aleph0.{u}) :=
    LeanFormalizations.CategoryTheory.preservesColimitsOfShape_smallObjectIteration rightHornInclusions Cardinal.aleph0
      (fun (i : rightHornInclusions.{u}.toSet) ↦ hornDomain (Subtype.property i))
      (fun (i : rightHornInclusions.{u}.toSet) ↦ hornCodomain (Subtype.property i))
  exact comp_preservesColimitsOfShape
    (SmallObject.iteration rightHornInclusions Cardinal.aleph0.{u}) Arrow.leftFunc

private def arrowOfNatTrans {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (α : F ⟶ G) : C ⥤ Arrow D where
  obj X := Arrow.mk (α.app X)
  map f := Arrow.homMk (F.map f) (G.map f) (α.naturality f)
  map_id _ := Arrow.hom_ext _ _ (F.map_id _) (G.map_id _)
  map_comp f g := Arrow.hom_ext _ _ (F.map_comp f g) (G.map_comp f g)

private theorem preservesColimitsOfShape_arrowOfNatTrans
    {C D : Type*} [Category* C] [Category* D] {J : Type u} [SmallCategory J]
    {F G : C ⥤ D} [PreservesColimitsOfShape J F] [PreservesColimitsOfShape J G]
    (α : F ⟶ G) : PreservesColimitsOfShape J (arrowOfNatTrans α) where
  preservesColimit {_K} := ⟨fun hc ↦ ⟨Comma.fstSndJointlyReflectColimit
    (show IsColimit (F.mapCocone _) from isColimitOfPreserves F hc)
    (show IsColimit (G.mapCocone _) from isColimitOfPreserves G hc)⟩⟩

variable (S : SSet.{u})

private def structureMap : Over.forget S ⟶ (Functor.const (Over S)).obj S where
  app X := X.hom
  naturality _ _ h := h.w.trans (Category.comp_id _).symm

private abbrev structureArrows := arrowOfNatTrans (structureMap S)

private theorem preservesColimitsOfShape_structureArrows
    {J : Type u} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (structureArrows S) := by
  have := IsFiltered.isConnected (C := J)
  let : PreservesColimitsOfShape J ((Functor.const (Over S)).obj S) :=
    ⟨fun {_} ↦ ⟨fun _ ↦ ⟨isColimitConstCocone J S⟩⟩⟩
  exact preservesColimitsOfShape_arrowOfNatTrans (structureMap S)

private def replace : Over S ⥤ Over S :=
  Over.lift (structureArrows S ⋙ rightHornFactorization.Z)
    (Functor.whiskerLeft (structureArrows S) rightHornFactorization.p)

private def replaceUnit : 𝟭 (Over S) ⟶ replace S where
  app X := Over.homMk (rightHornFactorization.i.app ((structureArrows S).obj X))
    rightHornFactorization.fac_app
  naturality _ _ g :=
    Over.OverMorphism.ext (rightHornFactorization.i.naturality ((structureArrows S).map g))

private theorem preservesColimitsOfShape_replace
    {J : Type u} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (replace S) := by
  have := preservesColimitsOfShape_structureArrows (J := J) S
  have := preservesColimitsOfShape_rightHornFactorization.{u} (J := J)
  have : PreservesColimitsOfShape J (replace S ⋙ Over.forget S) :=
    comp_preservesColimitsOfShape (structureArrows S) rightHornFactorization.Z
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (Over.forget S)

private abbrev ambientArrows : Arrow (Over S) ⥤ Arrow SSet.{u} := (Over.forget S).mapArrow

private def sliceMiddle : Arrow (Over S) ⥤ Over S :=
  Over.lift (ambientArrows S ⋙ rightHornFactorization.Z)
    (Functor.whiskerLeft (ambientArrows S) rightHornFactorization.p ≫
      Functor.whiskerLeft Arrow.rightFunc (structureMap S))

private def sliceLeftFactor : (Arrow.leftFunc : Arrow (Over S) ⥤ _) ⟶ sliceMiddle S where
  app f := Over.homMk (rightHornFactorization.i.app ((ambientArrows S).obj f)) (by
    let t := (ambientArrows S).obj f
    change rightHornFactorization.i.app t ≫ rightHornFactorization.p.app t ≫ f.right.hom = f.left.hom
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f.right.hom) (rightHornFactorization.fac_app (f := t))).trans f.hom.w))
  naturality _ _ g :=
    Over.OverMorphism.ext (rightHornFactorization.i.naturality ((ambientArrows S).map g))

private def sliceRightFactor : sliceMiddle S ⟶ Arrow.rightFunc where
  app f := Over.homMk (rightHornFactorization.p.app ((ambientArrows S).obj f)) rfl
  naturality _ _ g :=
    Over.OverMorphism.ext (rightHornFactorization.p.naturality ((ambientArrows S).map g))

/-- Forgetting the base maps on arrows in the slice preserves small filtered colimits. -/
theorem preservesColimitsOfShape_forgetMapArrow
    {J : Type u} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (Over.forget S).mapArrow := by
  change PreservesColimitsOfShape J (arrowOfNatTrans
    (Functor.whiskerRight Arrow.leftToRight (Over.forget S)))
  apply preservesColimitsOfShape_arrowOfNatTrans

private theorem preservesColimitsOfShape_sliceMiddle
    {J : Type u} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (sliceMiddle S) := by
  have := preservesColimitsOfShape_forgetMapArrow (J := J) S
  have := preservesColimitsOfShape_rightHornFactorization.{u} (J := J)
  have : PreservesColimitsOfShape J (sliceMiddle S ⋙ Over.forget S) :=
    comp_preservesColimitsOfShape (ambientArrows S) rightHornFactorization.Z
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (Over.forget S)

private def replaceTarget : Arrow (Over S) ⥤ Arrow (Over S) :=
  arrowOfNatTrans (Arrow.leftToRight ≫ Functor.whiskerLeft Arrow.rightFunc (replaceUnit S))

/-- Replace the target in the slice, then take the right factor of the
composite with the replacement unit. -/
def boundaryDetector : Arrow (Over S) ⥤ Arrow (Over S) :=
  replaceTarget S ⋙ arrowOfNatTrans (sliceRightFactor S)

/-- The detected arrow and its target structure map are right fibrations. -/
theorem rightFibrations_boundaryDetector (f : Arrow (Over S)) :
    rightFibrations ((boundaryDetector S).obj f).hom.left ∧
      rightFibrations ((boundaryDetector S).obj f).right.hom :=
  ⟨rightHornFactorization.hp ((ambientArrows S).obj ((replaceTarget S).obj f)),
    rightHornFactorization.hp ((structureArrows S).obj f.right)⟩

/-- Both the source and the target may vary in the filtered diagram. -/
theorem preservesColimitsOfShape_boundaryDetector
    {J : Type u} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (boundaryDetector S) := by
  have := preservesColimitsOfShape_replace (J := J) S
  have := preservesColimitsOfShape_sliceMiddle (J := J) S
  have : PreservesColimitsOfShape J (replaceTarget S) := by
    unfold replaceTarget
    apply preservesColimitsOfShape_arrowOfNatTrans
  have : PreservesColimitsOfShape J (arrowOfNatTrans (sliceRightFactor S)) :=
    preservesColimitsOfShape_arrowOfNatTrans _
  exact comp_preservesColimitsOfShape _ _

set_option backward.isDefEq.respectTransparency false in
/-- A slice map is inverted on components iff the detected arrow lifts
against the boundary inclusions (equivalently, all monos). -/
theorem equivalences_iff_rlp_boundaryDetector (f : Arrow (Over S)) :
    equivalences S f.hom ↔
      (monomorphisms SSet.{u}).rlp ((boundaryDetector S).obj f).hom.left := by
  let g := (replaceTarget S).obj f
  let j := (sliceLeftFactor S).app g
  let q := (sliceRightFactor S).app g
  have fac : f.hom ≫ (replaceUnit S).app f.right = j ≫ q :=
    by
      symm
      apply Over.OverMorphism.ext
      change rightHornFactorization.i.app ((ambientArrows S).obj g) ≫
        rightHornFactorization.p.app ((ambientArrows S).obj g) = ((ambientArrows S).obj g).hom
      exact rightHornFactorization.fac_app
  have hη : equivalences S ((replaceUnit S).app f.right) :=
    isIso_sliceComponents_map_of_rightAnodyne _ (rightHornFactorization.hi _)
  have hj : equivalences S j :=
    isIso_sliceComponents_map_of_rightAnodyne _ (rightHornFactorization.hi ((ambientArrows S).obj g))
  have hp : (trivialCofs S).rlp q := (rlp_iff q (rightHornFactorization.hp _)).2
    (rightHornFactorization.hp _)
  have e : equivalences S f.hom ↔ equivalences S q := by
    constructor
    · intro h
      exact (equivalences S).of_precomp j q hj (fac ▸ (equivalences S).comp_mem _ _ h hη)
    · intro h
      exact (equivalences S).of_postcomp _ _ hη (fac.symm ▸ (equivalences S).comp_mem j q hj h)
  rw [e]
  have h := congrArg (fun P : MorphismProperty (Over S) ↦ P q) (trivial_fibrations S)
  change ((trivialCofs S).rlp q ∧ equivalences S q) =
    (monomorphisms SSet.{u}).rlp q.left at h
  change equivalences S q ↔ (monomorphisms SSet.{u}).rlp q.left
  simpa only [hp, true_and] using Iff.of_eq h

/-- It suffices to test the literal boundary of each standard simplex. -/
theorem equivalences_iff_boundary_lifts (f : Arrow (Over S)) :
    equivalences S f.hom ↔ ∀ n : ℕ,
      HasLiftingProperty (SSet.boundary.{u} n).ι ((boundaryDetector S).obj f).hom.left := by
  rw [equivalences_iff_rlp_boundaryDetector, SSet.rlp_monomorphisms]
  constructor
  · intro h n
    exact h _ ⟨n⟩
  · rintro h _ _ _ ⟨n⟩
    exact h n

/-- Intrinsic contravariant equivalences are closed under small filtered
colimits. This is the slice class used in Cisinski 4.1.17. -/
theorem equivalences_stableUnderColimitsOfShape
    {J : Type u} [SmallCategory J] [IsFiltered J] :
    (equivalences S).IsStableUnderColimitsOfShape J := by
  constructor
  intro X Y cX cY hX hY f hf φ hφ
  let F := arrowOfNatTrans f
  let c : Cocone F := ⟨Arrow.mk φ, {
    app k := Arrow.homMk (cX.ι.app k) (cY.ι.app k) (hφ k)
    naturality _ _ h := Arrow.hom_ext _ _ (cX.w h) (cY.w h) }⟩
  have hc : IsColimit c := Comma.fstSndJointlyReflectColimit hX hY
  let D := boundaryDetector S ⋙ ambientArrows S
  have := preservesColimitsOfShape_boundaryDetector (J := J) S
  have := preservesColimitsOfShape_forgetMapArrow (J := J) S
  let p := Functor.whiskerLeft (F ⋙ D) Arrow.leftToRight
  let d := D.mapCocone c
  have hd : IsColimit d := isColimitOfPreserves D hc
  let hL := isColimitOfPreserves (Arrow.leftFunc : Arrow SSet.{u} ⥤ _) hd
  let hR := isColimitOfPreserves (Arrow.rightFunc : Arrow SSet.{u} ⥤ _) hd
  let eL := (colimit.isColimit _).coconePointUniqueUpToIso hL
  let eR := (colimit.isColimit _).coconePointUniqueUpToIso hR
  have he : eL.hom ≫ d.pt.hom = colimMap p ≫ eR.hom := by
    apply colimit.hom_ext
    intro k
    have h₁ : colimit.ι _ k ≫ eL.hom = (d.ι.app k).left :=
      (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom hL k
    have h₂ : colimit.ι _ k ≫ eR.hom = (d.ι.app k).right :=
      (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom hR k
    rw [← Category.assoc, h₁, ι_colimMap_assoc, h₂]
    exact Arrow.w (d.ι.app k)
  have hP : (monomorphisms SSet.{u}).rlp (colimMap p) :=
    SSet.rlp_monomorphisms_colimitMap_of_filtered p
      (fun k ↦ (equivalences_iff_rlp_boundaryDetector S (F.obj k)).1 (hf k))
  apply (equivalences_iff_rlp_boundaryDetector S (Arrow.mk φ)).2
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff (Arrow.isoMk eL eR he)).1 hP

/-- Cisinski [4.1.17](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=159)
for a model on the original slice with the clauses of 4.1.5. -/
theorem weakEquivalences_stableUnderColimitsOfShape [HomotopicalAlgebra.ModelCategory (Over S)]
    (M : IsContravariantModel S) {J : Type u} [SmallCategory J] [IsFiltered J] :
    (HomotopicalAlgebra.weakEquivalences (Over S)).IsStableUnderColimitsOfShape J := by
  rw [M.classes.2.1]
  exact equivalences_stableUnderColimitsOfShape S

end

end LeanFormalizations.Quasicategories.RightFibrationCategory.Contravariant
