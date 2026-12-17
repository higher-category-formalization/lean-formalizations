module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
import LeanFormalizations.Quasicategories.PullbackRelativeDeformation
import LeanFormalizations.Quasicategories.StandardSimplexCylinderCollapse
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# The trivial vertex-fiber criterion for Kan fibrations

Pull a lifting problem back to its base simplex. The standard simplex deformation
onto its initial vertex lifts to a relative deformation of the total simplicial
set. Extend the moved boundary in the strict initial fiber and use an ordinary
anodyne prism to recover a lift over the given simplex.

[HTT Remark 2.1.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=86)
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.CompleteSegalSpaces (anodyneExtensions_initialVertexStdSimplexOne)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

/-- A Kan fibration whose strict vertex fibers lift against all monomorphisms
also lifts against all monomorphisms. This is the Kan-fibration step used in
HTT Remark 2.1.3.5. -/
theorem rlp_monomorphisms_of_fibration_of_trivial_vertexFibers {X Y : SSet.{u}}
    (p : X ⟶ Y) [Fibration p]
    (hv : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y,
      (monomorphisms SSet.{u}).rlp (terminal.from (pullback p v))) :
    (monomorphisms SSet.{u}).rlp p := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a g} sq ↦ ?_⟩
  let i := (boundary.{u} n).ι
  let q := pullback.snd p g
  let : Fibration q := (SSet.modelCategoryQuillen.fibration_iff q).2
    (SSet.modelCategoryQuillen.J.rlp.of_isPullback (IsPullback.of_hasPullback p g)
      ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance))
  have hq := (HomotopicalAlgebra.fibration_iff q).1 inferInstance
  let α := pullback.lift a i sq.w
  have hα : α ≫ q = i := pullback.lift_snd _ _ _
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let r := stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})
  let c := standardSimplexCylinderCollapse.{u} n
  have hvr : v ≫ r = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have : Mono v := mono_of_mono_fac hvr
  have hc₀ : SSet.ι₀ ≫ c = r ≫ v := by
    dsimp only [c, v]
    rw [(standardSimplexCylinderCollapse_endpoints n).1, SSet.comp_const]
  have hc₁ : SSet.ι₁ ≫ c = 𝟙 _ := (standardSimplexCylinderCollapse_endpoints n).2
  have hcFiber : v ▷ (Δ[1] : SSet.{u}) ≫ c = fst _ _ ≫ v := by
    have cylinder : v ▷ (Δ[1] : SSet.{u}) =
        snd (Δ[0] : SSet.{u}) Δ[1] ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc,
          CartesianMonoidalCategory.lift_fst, v, SSet.comp_const]
      · simp
    rw [cylinder, Category.assoc, standardSimplexCylinderCollapse_initialEdge]
    simp only [v, SSet.comp_const]
  obtain ⟨s, H, _, _, h₀, h₁, _, hBase⟩ :=
    exists_pullback_relativeDeformationRetraction v q r hvr
      c hc₀ hc₁ hcFiber
  -- Move the given boundary into the initial fiber with the retraction.
  let j := pullback.snd v q
  let e := pullbackSymmetry v q ≪≫ pullbackLeftPullbackSndIso p g v
  have he : (monomorphisms SSet.{u}).rlp (terminal.from (pullback v q)) := by
    rw [show terminal.from (pullback v q) = e.hom ≫ terminal.from _ from terminal.hom_ext _ _]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_of_isIso _ _) (hv (v ≫ g))
  let fiberSquare : CommSq (α ≫ s) i (terminal.from _) (terminal.from (Δ[n] : SSet.{u})) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨lower⟩ := ((he i (monomorphisms.infer_property i)).sq_hasLift fiberSquare).exists_lift
  let b := lower.l ≫ j
  have hb : b ≫ q = SSet.ι₀ ≫ c := by
    rw [hc₀]
    calc
      b ≫ q = lower.l ≫ pullback.fst v q ≫ v := by
        change (lower.l ≫ pullback.snd v q) ≫ q = _
        rw [Category.assoc, ← pullback.condition]
      _ = r ≫ v := congrArg (· ≫ v)
        (stdSimplex.isTerminalObj₀.hom_ext (lower.l ≫ pullback.fst v q) r)
  let side := α ▷ (Δ[1] : SSet.{u}) ≫ H
  have side₀ : SSet.ι₀ ≫ side = i ≫ b := by
    calc
      SSet.ι₀ ≫ side = α ≫ s ≫ j := by
        dsimp only [side, j]
        rw [SSet.ι₀_comp_assoc, h₀]
      _ = i ≫ b := by simp only [b, ← Category.assoc, lower.fac_left]
  have side₁ : SSet.ι₁ ≫ side = α := by
    simp only [side, SSet.ι₁_comp_assoc, h₁, Category.comp_id]
  have sideBase : side ≫ q = i ▷ (Δ[1] : SSet.{u}) ≫ c := by
    dsimp only [side]
    rw [Category.assoc, hBase, ← MonoidalCategory.comp_whiskerRight_assoc, hα]
  -- Fill the prism over the base deformation and read its upper endpoint.
  let d := stdSimplex.δ.{u} (1 : Fin 2)
  have hEndpoint (T : SSet.{u}) : T ◁ d = fst T Δ[0] ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [d]
    · simp [d, stdSimplex.δ_one_eq_const, SSet.comp_const]
  let prism := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i d
  let base := fst (Δ[n] : SSet.{u}) Δ[0] ≫ b
  have agree : i ▷ (Δ[0] : SSet.{u}) ≫ base = _ ◁ d ≫ side := by
    simp only [base, hEndpoint, Category.assoc, side₀,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
  let sides := prism.isPushout.desc base side agree
  have sidesOver : sides ≫ q = prism.ι ≫ c := by
    apply prism.isPushout.hom_ext
    · rw [← Category.assoc, prism.isPushout.inl_desc, ← Category.assoc prism.inl, prism.inl_ι]
      change (fst (Δ[n] : SSet.{u}) Δ[0] ≫ b) ≫ q = (Δ[n] : SSet.{u}) ◁ d ≫ c
      simp only [hEndpoint, Category.assoc, hb]
    · rw [← Category.assoc, prism.isPushout.inr_desc, ← Category.assoc prism.inr, prism.inr_ι]
      exact sideBase
  let prismSquare : CommSq sides prism.ι q c := ⟨sidesOver⟩
  have hlift := SSet.anodyneExtensions_pushoutObjObjι prism
    anodyneExtensions_initialVertexStdSimplexOne q hq
  obtain ⟨filling⟩ := (hlift.sq_hasLift prismSquare).exists_lift
  let l := SSet.ι₁ ≫ filling.l
  have hSide : i ▷ (Δ[1] : SSet.{u}) ≫ filling.l = side := by
    have h := prism.inr_ι
    change prism.inr ≫ prism.ι = i ▷ (Δ[1] : SSet.{u}) at h
    rw [← h, Category.assoc, filling.fac_left, prism.isPushout.inr_desc]
  have hTop : i ≫ l = α := by
    change i ≫ SSet.ι₁ ≫ filling.l = α
    rw [← SSet.ι₁_comp_assoc, hSide, side₁]
  have hProj : l ≫ q = 𝟙 _ := by
    change (SSet.ι₁ ≫ filling.l) ≫ q = 𝟙 _
    rw [Category.assoc, filling.fac_right, hc₁]
  refine CommSq.HasLift.mk' ⟨l ≫ pullback.fst p g, ?_, ?_⟩
  · rw [← Category.assoc, hTop, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hProj, Category.id_comp]

end LeanFormalizations.Quasicategories
