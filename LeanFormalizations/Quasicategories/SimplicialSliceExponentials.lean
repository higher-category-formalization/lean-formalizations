module

public import LeanFormalizations.Quasicategories.SimplicialDependentProduct
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# Exponentials in slices of simplicial sets

Product over a simplicial base has a right adjoint, using the dependent
product along the exponent's structure map. The canonical exponential
comparison under pullback is invertible because the corresponding Frobenius
map is a comparison between two pullbacks.

The ordinary slice exponential is used in
[Kerodon, Proposition 7.7.3.17](https://kerodon.net/tag/05UY).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

variable {C : Type*} [Category C] [HasPullbacks C]

/-- Tensoring on the right in a slice is pullback along the parameter's structure
map followed by pushforward to the original slice. -/
def tensorRightIsoPullbackMap {S : C} (A : Over S) :
    tensorRight A ≅ Over.pullback A.hom ⋙ Over.map A.hom :=
  NatIso.ofComponents (fun X ↦ Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (pullback.snd X.hom A.hom ≫ A.hom) = pullback.fst X.hom A.hom ≫ X.hom
    rw [Category.id_comp, pullback.condition])) (by
    intro X Y f
    apply Over.OverMorphism.ext
    change (f ▷ A).left ≫ 𝟙 _ = 𝟙 _ ≫ ((Over.pullback A.hom).map f).left
    simp only [Category.comp_id, Category.id_comp]
    apply pullback.hom_ext <;> simp)

@[simp]
theorem tensorRightIsoPullbackMap_hom_left {S : C} (A B : Over S) :
    ((tensorRightIsoPullbackMap B).app A).hom.left = 𝟙 (pullback A.hom B.hom) := by
  simp [tensorRightIsoPullbackMap]

/-- The cartesian closure for Mathlib's pullback tensor in the slice over any simplicial set.
Use this with the local `Over.cartesianMonoidalCategory` instance. -/
@[instance_reducible]
def simplicialSliceMonoidalClosed (S : SSet.{u}) : MonoidalClosed (Over S) where
  closed A := by
    let : (Over.pullback A.hom).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint A.hom
    let adj := (Adjunction.ofIsLeftAdjoint (Over.pullback A.hom)).comp
      (Over.mapPullbackAdj A.hom)
    exact
      { rightAdj := _
        adj := adj.ofNatIsoLeft
          (BraidedCategory.tensorLeftIsoTensorRight A ≪≫ tensorRightIsoPullbackMap A).symm }

private theorem overFrobeniusApp_isIso {S T : C} (g : T ⟶ S) (A : Over S) (B : Over T) :
    IsIso ((frobeniusMorphism (Over.pullback g) (Over.mapPullbackAdj g) A).app B) := by
  let P := (Over.pullback g).obj A
  have h : IsPullback (pullback.fst P.hom B.hom ≫ pullback.fst A.hom g)
      (pullback.snd P.hom B.hom) A.hom (B.hom ≫ g) :=
    (IsPullback.of_hasPullback P.hom B.hom).paste_horiz (IsPullback.of_hasPullback A.hom g)
  let e : (Over.map g).obj (P ⊗ B) ≅ A ⊗ (Over.map g).obj B :=
    Over.isoMk h.isoPullback (by
      change h.isoPullback.hom ≫ pullback.fst A.hom (B.hom ≫ g) ≫ A.hom =
        (pullback.fst P.hom B.hom ≫ P.hom) ≫ g
      rw [h.isoPullback_hom_fst_assoc, Category.assoc, pullback.condition, Category.assoc]
      rfl)
  let k := (frobeniusMorphism (Over.pullback g) (Over.mapPullbackAdj g) A).app B
  have hk : k = e.hom := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change k.left ≫ pullback.fst A.hom (B.hom ≫ g) =
        h.isoPullback.hom ≫ pullback.fst A.hom (B.hom ≫ g)
      rw [h.isoPullback_hom_fst]
      have hf : k ≫ fst A ((Over.map g).obj B) =
          (Over.map g).map (fst P B) ≫ (Over.mapPullbackAdj g).counit.app A := by
        simp [k, P, frobeniusMorphism, whiskerRight_fst]
      simpa [P] using congrArg (·.left) hf
    · change k.left ≫ pullback.snd A.hom (B.hom ≫ g) =
        h.isoPullback.hom ≫ pullback.snd A.hom (B.hom ≫ g)
      rw [h.isoPullback_hom_snd]
      have hs : k ≫ snd A ((Over.map g).obj B) = (Over.map g).map (snd P B) := by
        simp [k, P, frobeniusMorphism, whiskerRight_snd]
      exact congrArg (·.left) hs
  change IsIso k
  rw [hk]
  infer_instance

attribute [local instance] simplicialSliceMonoidalClosed

/-- Pullback preserves the chosen slice exponentials along any simplicial map.
The comparison is Mathlib's `expComparison`, so its evaluation equation is `expComparison_ev`. -/
theorem simplicialSlicePullback_monoidalClosed {S T : SSet.{u}} (g : T ⟶ S) :
    MonoidalClosedFunctor (Over.pullback g) where
  comparison_iso A := by
    let : ∀ B, IsIso ((frobeniusMorphism (Over.pullback g) (Over.mapPullbackAdj g) A).app B) :=
      overFrobeniusApp_isIso g A
    let : IsIso (frobeniusMorphism (Over.pullback g) (Over.mapPullbackAdj g) A) :=
      NatIso.isIso_of_isIso_app _
    exact expComparison_iso_of_frobeniusMorphism_iso _ (Over.mapPullbackAdj g) A

end

end LeanFormalizations.Quasicategories
