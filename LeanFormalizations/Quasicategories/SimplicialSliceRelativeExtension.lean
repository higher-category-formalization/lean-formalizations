module

public import LeanFormalizations.Quasicategories.SimplicialSliceExponentials

import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# Exact extensions in a simplicial slice

The pullback of the restriction exponential along a fixed map represents
families of its extensions over the base. This gives the ordinary extension
object used to assemble the local lifting problems in the proof of HTT
Proposition 3.1.3.5, printed pp. 156–157.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst)

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory simplicialSliceMonoidalClosed

variable {S : SSet.{u}} {A B C T T' : Over S}

private def relativeExtensionPoint (u : A ⟶ C) : Over.mk (𝟙 S) ⟶ (ihom A).obj C :=
  curry (fst A (Over.mk (𝟙 S)) ≫ u)

/-- The object of extensions of `u` along `i` in the simplicial slice. -/
def simplicialSliceRelativeExtension (i : A ⟶ B) (u : A ⟶ C) : Over S :=
  pullback ((pre i).app C) (relativeExtensionPoint u)

/-- Maps into the extension object are exactly the families of maps with
the prescribed restriction along the slice product of `i` with the parameter. -/
def simplicialSliceRelativeExtensionHomEquiv (i : A ⟶ B) (u : A ⟶ C) (T : Over S) :
    (T ⟶ simplicialSliceRelativeExtension i u) ≃
      {h : B ⊗ T ⟶ C // (i ▷ T) ≫ h = fst A T ≫ u} := by
  unfold simplicialSliceRelativeExtension
  let point : T ⟶ Over.mk (𝟙 S) := Over.homMk T.hom (Category.comp_id _)
  have uniquePoint (p : T ⟶ Over.mk (𝟙 S)) : p = point := by
    apply Over.OverMorphism.ext
    change p.left = T.hom
    have comm : p.left ≫ 𝟙 S = T.hom := Over.w p
    exact (Category.comp_id p.left).symm.trans comm
  have endpoint : uncurry (point ≫ relativeExtensionPoint u) = fst A T ≫ u := by
    rw [relativeExtensionPoint, uncurry_natural_left, uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  refine
    { toFun := fun k ↦ ⟨uncurry (k ≫ pullback.fst ((pre i).app C) (relativeExtensionPoint u)), ?_⟩
      invFun := fun h ↦ pullback.lift (curry h.1) point ?_
      left_inv := ?_
      right_inv := ?_ }
  · rw [← uncurry_pre_app, Category.assoc, pullback.condition, ← Category.assoc,
      uniquePoint (k ≫ pullback.snd _ _), endpoint]
  · apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, h.property, endpoint]
  · intro k
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, curry_uncurry]
    · rw [pullback.lift_snd, uniquePoint (k ≫ pullback.snd _ _)]
  · intro h
    apply Subtype.ext
    simp only [pullback.lift_fst, uncurry_curry]

/-- Restricting the parameter in the classifier restricts its actual family. -/
theorem simplicialSliceRelativeExtensionHomEquiv_precomp (i : A ⟶ B) (u : A ⟶ C)
    (g : T' ⟶ T) (k : T ⟶ simplicialSliceRelativeExtension i u) :
    (simplicialSliceRelativeExtensionHomEquiv i u T' (g ≫ k)).1 =
      (B ◁ g) ≫ (simplicialSliceRelativeExtensionHomEquiv i u T k).1 := by
  change T ⟶ pullback ((pre i).app C) (relativeExtensionPoint u) at k
  let p := pullback.fst ((pre i).app C) (relativeExtensionPoint u)
  change uncurry ((g ≫ k) ≫ p) = (B ◁ g) ≫ uncurry (k ≫ p)
  rw [Category.assoc, uncurry_natural_left]

private def baseChangeHomEquiv (T B C : Over S) :
    (B ⊗ T ⟶ C) ≃ ((Over.pullback T.hom).obj B ⟶ (Over.pullback T.hom).obj C) :=
  (((tensorRightIsoPullbackMap T).app B).homFromEquiv).trans
    ((Over.mapPullbackAdj T.hom).homEquiv _ _)

private theorem baseChangeHomEquiv_symm_precomp (T : Over S) (i : A ⟶ B)
    (h : (Over.pullback T.hom).obj B ⟶ (Over.pullback T.hom).obj C) :
    (baseChangeHomEquiv T A C).symm ((Over.pullback T.hom).map i ≫ h) =
      (i ▷ T) ≫ (baseChangeHomEquiv T B C).symm h := by
  let e := tensorRightIsoPullbackMap T
  let adj := Over.mapPullbackAdj T.hom
  have naturality : (e.app A).hom ≫ (Over.map T.hom).map ((Over.pullback T.hom).map i) =
      (i ▷ T) ≫ (e.app B).hom := (e.hom.naturality i).symm
  change (e.app A).hom ≫ (adj.homEquiv _ _).symm ((Over.pullback T.hom).map i ≫ h) =
    (i ▷ T) ≫ (e.app B).hom ≫ (adj.homEquiv _ _).symm h
  rw [Adjunction.homEquiv_naturality_left_symm, ← Category.assoc, naturality, Category.assoc]

private theorem baseChangeHomEquiv_symm_left (T : Over S)
    (h : (Over.pullback T.hom).obj B ⟶ (Over.pullback T.hom).obj C) :
    ((baseChangeHomEquiv T B C).symm h).left = h.left ≫ pullback.fst C.hom T.hom := by
  let e := tensorRightIsoPullbackMap T
  let adj := Over.mapPullbackAdj T.hom
  change ((e.app B).hom ≫ (adj.homEquiv _ _).symm h).left = _
  simp only [Adjunction.homEquiv_counit, Over.comp_left, e, adj,
    tensorRightIsoPullbackMap_hom_left, Over.map_map_left, Over.mapPullbackAdj_counit_app,
    Over.homMk_left]
  exact Category.id_comp _

private theorem baseChangeHomEquiv_symm_map (T : Over S) (u : A ⟶ C) :
    (baseChangeHomEquiv T A C).symm ((Over.pullback T.hom).map u) =
      fst A T ≫ u := by
  apply Over.OverMorphism.ext
  rw [baseChangeHomEquiv_symm_left, Over.comp_left, Over.fst_left]
  exact pullback.lift_fst _ _ _

/-- A map into the extension object is an exact extension after actual
pullback to the test object's base. -/
def simplicialSliceRelativeExtensionBaseChangeEquiv (i : A ⟶ B) (u : A ⟶ C) (T : Over S) :
    (T ⟶ simplicialSliceRelativeExtension i u) ≃
      {h : (Over.pullback T.hom).obj B ⟶ (Over.pullback T.hom).obj C //
        (Over.pullback T.hom).map i ≫ h = (Over.pullback T.hom).map u} :=
  (simplicialSliceRelativeExtensionHomEquiv i u T).trans
    (Equiv.subtypeEquiv (baseChangeHomEquiv T B C).symm (fun h ↦ by
      rw [← baseChangeHomEquiv_symm_precomp, ← baseChangeHomEquiv_symm_map]
      exact ⟨congrArg _, fun eq ↦ (baseChangeHomEquiv T A C).symm.injective eq⟩)).symm

/-- The first projection of the chosen pullback extension is the classified
family as a map to the original target. -/
theorem simplicialSliceRelativeExtensionBaseChangeEquiv_fst
    (i : A ⟶ B) (u : A ⟶ C) (k : T ⟶ simplicialSliceRelativeExtension i u) :
    (simplicialSliceRelativeExtensionBaseChangeEquiv i u T k).1.left ≫
      pullback.fst C.hom T.hom = (simplicialSliceRelativeExtensionHomEquiv i u T k).1.left := by
  change (baseChangeHomEquiv T B C (simplicialSliceRelativeExtensionHomEquiv i u T k).1).left ≫
    pullback.fst C.hom T.hom = _
  rw [← baseChangeHomEquiv_symm_left, Equiv.symm_apply_apply]

/-- Restriction along a map of test objects commutes with the classified
extension, using the actual comparison maps between the chosen pullbacks. -/
theorem simplicialSliceRelativeExtensionBaseChangeEquiv_precomp
    (i : A ⟶ B) (u : A ⟶ C) (g : T' ⟶ T) (k : T ⟶ simplicialSliceRelativeExtension i u) :
    (simplicialSliceRelativeExtensionBaseChangeEquiv i u T' (g ≫ k)).1.left ≫ (C ◁ g).left =
      (B ◁ g).left ≫ (simplicialSliceRelativeExtensionBaseChangeEquiv i u T k).1.left := by
  apply pullback.hom_ext
  · simp only [Category.assoc, Over.whiskerLeft_left_fst,
      simplicialSliceRelativeExtensionBaseChangeEquiv_fst]
    exact congrArg Over.Hom.left (simplicialSliceRelativeExtensionHomEquiv_precomp i u g k)
  · have overBase {D E : Over S} {V : Over S}
        (h : (Over.pullback V.hom).obj D ⟶ (Over.pullback V.hom).obj E) :
        h.left ≫ pullback.snd E.hom V.hom = pullback.snd D.hom V.hom := Over.w h
    let h' := (simplicialSliceRelativeExtensionBaseChangeEquiv i u T' (g ≫ k)).1
    let h := (simplicialSliceRelativeExtensionBaseChangeEquiv i u T k).1
    change (h'.left ≫ (C ◁ g).left) ≫ pullback.snd C.hom T.hom =
      ((B ◁ g).left ≫ h.left) ≫ pullback.snd C.hom T.hom
    calc
      _ = h'.left ≫ pullback.snd C.hom T'.hom ≫ g.left := by
        rw [Category.assoc, Over.whiskerLeft_left_snd]
      _ = pullback.snd B.hom T'.hom ≫ g.left := by
        rw [← Category.assoc, overBase (V := T') h']
      _ = (B ◁ g).left ≫ pullback.snd B.hom T.hom := (Over.whiskerLeft_left_snd g).symm
      _ = _ := by rw [Category.assoc, overBase (V := T) h]

end

end LeanFormalizations.Quasicategories
