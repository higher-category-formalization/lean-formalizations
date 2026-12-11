module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplexBaseChange
public import LeanFormalizations.Quasicategories.SmoothMapsRightHornCriterion

import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Smoothness of covariant mapping simplex projections

For a right horn, every simplex outside the horn starts at the initial
vertex. This identifies its complement in the mapping simplex with the
corresponding complement in the product with the initial fiber. The
resulting pushout proves the right-horn tests for smoothness, as used in
[HTT §4.1.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L478-L493).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

private def initialFiberMap {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) (i : Fin (n + 1)) :
    A.obj 0 ⟶ A.obj i := A.map (homOfLE (Fin.zero_le i))

private theorem initialFiberMap_isIso {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    {i : Fin (n + 1)} (hi : i = 0) : IsIso (initialFiberMap A i) := by
  subst i
  have h : (homOfLE (Fin.zero_le (0 : Fin (n + 1)))) = 𝟙 _ := Subsingleton.elim _ _
  rw [initialFiberMap, h, A.map_id]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private def productToMappingSimplex {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) :
    A.obj 0 ⊗ (Δ[n] : SSet.{u}) ⟶ covariantMappingSimplex A where
  app d := ↾fun x ↦
    let f := stdSimplex.objEquiv x.2
    ⟨f, (initialFiberMap A (f.toOrderHom 0)).app d x.1⟩
  naturality {d d'} r := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, t⟩
    let f := stdSimplex.objEquiv t
    refine Sigma.ext rfl (heq_of_eq ?_)
    have h : initialFiberMap A ((r.unop ≫ f).toOrderHom 0) =
        initialFiberMap A (f.toOrderHom 0) ≫ A.map (covariantMappingSimplexFirstVertexMap r f) := by
      unfold initialFiberMap
      rw [← A.map_comp]
      exact congrArg (A.map) (Subsingleton.elim _ _)
    change (initialFiberMap A ((r.unop ≫ f).toOrderHom 0)).app d' ((A.obj 0).map r x) =
      (A.map (covariantMappingSimplexFirstVertexMap r f)).app d'
        ((A.obj (f.toOrderHom 0)).map r ((initialFiberMap A (f.toOrderHom 0)).app d x))
    rw [h, NatTrans.comp_app]
    exact congrArg ((A.map (covariantMappingSimplexFirstVertexMap r f)).app d')
      (ConcreteCategory.congr_hom ((initialFiberMap A (f.toOrderHom 0)).naturality r) x)

private theorem productToMappingSimplex_projection {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) :
    productToMappingSimplex A ≫ covariantMappingSimplexProjection A = snd (A.obj 0) Δ[n] := by
  ext d x
  exact Equiv.symm_apply_apply _ _

private theorem firstVertex_zero_of_outside_rightHorn {n m : ℕ} {i : Fin (n + 1)}
    (hi : 0 < i) (t : (Δ[n] : SSet.{u}) _⦋m⦌) (ht : t ∉ (horn n i).obj (op ⦋m⦌)) :
    (stdSimplex.objEquiv t).toOrderHom 0 = 0 := by
  have h : (0 : Fin (n + 1)) ∈ Set.range ⇑t := by
    by_contra h
    exact ht ((mem_horn_iff_notMem_range t i).2 ⟨0, hi.ne, h⟩)
  obtain ⟨k, hk⟩ := h
  exact le_antisymm (hk ▸ stdSimplex.monotone_apply t (Fin.zero_le k)) (Fin.zero_le _)

private theorem isPullback_tensor_snd (Z : SSet.{u}) {K L : SSet.{u}} (j : K ⟶ L) :
    IsPullback (snd Z K) (Z ◁ j) j (snd Z L) := by
  apply IsPullback.mk' (CartesianMonoidalCategory.whiskerLeft_snd Z j).symm
  · intro U f g h₁ h₂
    apply CartesianMonoidalCategory.hom_ext
    · simpa [Category.assoc] using congrArg (· ≫ fst Z L) h₂
    · exact h₁
  · intro U f g w
    refine ⟨lift (g ≫ fst Z L) f, by simp, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa [Category.assoc] using w

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of a right horn into the standard base of a covariant mapping
simplex is right anodyne. -/
theorem rightAnodyneExtensions_covariantMappingSimplex_horn {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u})
    (i : Fin (n + 2)) (hi : 0 < i) :
    rightAnodyneExtensions (pullback.fst (covariantMappingSimplexProjection A)
      (horn (n + 1) i).ι) := by
  let K := (Λ[n + 1, i] : SSet.{u})
  let j : K ⟶ Δ[n + 1] := (horn (n + 1) i).ι
  let p := covariantMappingSimplexProjection A
  let b := productToMappingSimplex A
  let l := A.obj 0 ◁ j
  let t : (A.obj 0 ⊗ K) ⟶ pullback p j := pullback.lift (l ≫ b) (snd (A.obj 0) K) (by
    simp [l, b, p, Category.assoc, productToMappingSimplex_projection])
  let r := pullback.fst p j
  have square : IsPullback t l r b := by
    apply IsPullback.of_right _ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback p j).flip
    simpa [t, l, b, p, productToMappingSimplex_projection] using isPullback_tensor_snd (A.obj 0) j
  have pushout : IsPushout t l r b := by
    apply IsPushout.of_forall_isPushout_app
    rintro ⟨⟨m⟩⟩
    let d := op ⦋m⦌
    let : Mono r := (IsPullback.of_hasPullback p j).mono_fst_of_mono
    let : Mono (r.app d) := (NatTrans.mono_iff_mono_app r).1 inferInstance d
    refine Types.isPushout_of_isPullback_of_mono' (square.app d) ?_ ?_
    · rw [Set.eq_univ_iff_forall]
      rintro ⟨f, x⟩
      let z := stdSimplex.objEquiv.{u}.symm f
      by_cases h : z ∈ (horn (n + 1) i).obj d
      · left
        obtain ⟨y, hy, _⟩ := Types.exists_of_isPullback ((IsPullback.of_hasPullback p j).app d)
          ⟨f, x⟩ ⟨z, h⟩ rfl
        exact ⟨y, hy⟩
      · right
        have h₀ : f.toOrderHom 0 = 0 := by
          simpa only [z, Equiv.apply_symm_apply] using firstVertex_zero_of_outside_rightHorn hi z h
        let e := (initialFiberMap A (f.toOrderHom 0)).app d
        let : IsIso (initialFiberMap A (f.toOrderHom 0)) := initialFiberMap_isIso A h₀
        refine ⟨⟨inv e x, z⟩, ?_⟩
        change (⟨f, e (inv e x)⟩ : (covariantMappingSimplex A).obj d) = ⟨f, x⟩
        exact congrArg (Sigma.mk f) (ConcreteCategory.congr_hom (IsIso.inv_hom_id e) x)
    · rintro ⟨x, v⟩ ⟨y, w⟩ hv hw h
      have hbase : v = w := stdSimplex.objEquiv.injective (congrArg Sigma.fst h)
      subst w
      have houtside : v ∉ (horn (n + 1) i).obj d := fun hin ↦ hv ⟨⟨x, ⟨v, hin⟩⟩, rfl⟩
      have h₀ := firstVertex_zero_of_outside_rightHorn hi v houtside
      let f := stdSimplex.objEquiv v
      let e := (initialFiberMap A (f.toOrderHom 0)).app d
      let : IsIso (initialFiberMap A (f.toOrderHom 0)) := initialFiberMap_isIso A h₀
      change (⟨f, e x⟩ : (covariantMappingSimplex A).obj d) = ⟨f, e y⟩ at h
      have same : e x = e y := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact Prod.ext ((mono_iff_injective e).1 inferInstance same) rfl
  have hj : rightAnodyneExtensions j := fun _ _ q hq ↦ hq _ (rightHornInclusions.intro i hi)
  have hl : rightAnodyneExtensions l :=
    rightAnodyneExtensions_cartesianPushoutProduct hj
      (.ofIsInitialLeft (curriedTensor _) (initial.to (A.obj 0)) j initialIsInitial)
  exact rightFibrations.llp.of_isPushout pushout hl

set_option backward.isDefEq.respectTransparency false in
/-- The projection from a covariant mapping simplex to the standard simplex is smooth. -/
theorem smoothMaps_covariantMappingSimplexProjection {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) :
    smoothMaps (covariantMappingSimplexProjection A) := by
  apply (smoothMaps_iff_rightHornPullbacks _).2
  intro m i hi b
  obtain ⟨g, rfl⟩ := stdSimplex.map_surjective b
  let restricted := g.toOrderHom.toFunctor ⋙ A
  let q := covariantMappingSimplexProjection restricted
  let p := covariantMappingSimplexProjection A
  let j := (horn (m + 1) i).ι
  let sq := isPullback_covariantMappingSimplexMap A g
  let hornSquare := (IsPullback.of_hasPullback q j).paste_horiz sq
  let sourceSquare : IsPullback (pullback.snd q j) (pullback.fst q j ≫ covariantMappingSimplexMap A g)
      (j ≫ stdSimplex.map g) p := hornSquare.flip
  let targetSquare : IsPullback q (covariantMappingSimplexMap A g) (stdSimplex.map g) p := sq.flip
  let jOver : Over.mk (j ≫ stdSimplex.map g) ⟶ Over.mk (stdSimplex.map g) := Over.homMk j rfl
  let comparison : Arrow.mk (pullback.fst q j) ≅ Arrow.mk ((Over.pullback p).map jOver).left :=
    Arrow.isoMk sourceSquare.isoPullback targetSquare.isoPullback (by
      change sourceSquare.isoPullback.hom ≫ ((Over.pullback p).map jOver).left =
        pullback.fst q j ≫ targetSquare.isoPullback.hom
      apply pullback.hom_ext
      · simp only [Category.assoc, Over.pullback_map_left, Over.mk_hom, jOver, Over.homMk_left,
          pullback.lift_fst, sourceSquare.isoPullback_hom_fst_assoc, targetSquare.isoPullback_hom_fst]
        exact (pullback.condition (f := q) (g := j)).symm
      · simp only [Category.assoc, Over.pullback_map_left, Over.mk_hom, pullback.lift_snd,
          sourceSquare.isoPullback_hom_snd, targetSquare.isoPullback_hom_snd])
  exact (rightFibrations.llp.arrow_mk_iso_iff comparison).1
    (rightAnodyneExtensions_covariantMappingSimplex_horn restricted i hi)

end LeanFormalizations.Quasicategories
