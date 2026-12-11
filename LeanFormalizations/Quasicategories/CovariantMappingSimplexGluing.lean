module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplexBaseChange
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# First-face gluing for the covariant mapping simplex

The mapping simplex is obtained from its restriction to a base containing the
face opposite zero by gluing on the product with the initial fiber. The
specialization to the first coface supplies the dimension induction in the
covariant form of
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L398-L402).
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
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
/-- Map the product with the initial fiber into the mapping simplex over the base. -/
def covariantMappingSimplexInitialProductMap {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) :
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

/-- The initial product map uses the diagram arrow from zero to the first vertex of each simplex. -/
theorem covariantMappingSimplexInitialProductMap_app {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (d : SimplexCategoryᵒᵖ) (x : (A.obj 0).obj d) (t : (Δ[n] : SSet.{u}).obj d) :
    (covariantMappingSimplexInitialProductMap A).app d (x, t) =
      let f := stdSimplex.objEquiv t
      ⟨f, (A.map (homOfLE (Fin.zero_le (f.toOrderHom 0)))).app d x⟩ := by
  rfl

/-- The initial product map lies over the second projection. -/
theorem covariantMappingSimplexInitialProductMap_projection {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) :
    covariantMappingSimplexInitialProductMap A ≫ covariantMappingSimplexProjection A = snd (A.obj 0) Δ[n] := by
  ext d x
  exact Equiv.symm_apply_apply _ _

private theorem firstVertex_zero_of_outside_range {n m : ℕ} {K : SSet.{u}}
    {j : K ⟶ Δ[n + 1]} (hface : stdSimplex.face {0}ᶜ ≤ Subcomplex.range j)
    (z : (Δ[n + 1] : SSet.{u}) _⦋m⦌)
    (hz : z ∉ (Subcomplex.range j).obj (op ⦋m⦌)) :
    (stdSimplex.objEquiv z).toOrderHom 0 = 0 := by
  have h : (0 : Fin (n + 2)) ∈ Set.range ⇑z := by
    by_contra h
    apply hz
    apply hface _
    rw [stdSimplex.mem_face_iff]
    intro k
    exact Finset.mem_compl.2 (Finset.notMem_singleton.2 (fun hk ↦ h ⟨k, hk⟩))
  obtain ⟨k, hk⟩ := h
  exact le_antisymm (hk ▸ stdSimplex.monotone_apply z (Fin.zero_le k)) (Fin.zero_le _)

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

/-- Restrict the initial product map to the actual pullback over the new base. -/
noncomputable def covariantMappingSimplexProductRestriction {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    {K : SSet.{u}} (j : K ⟶ Δ[n]) : A.obj 0 ⊗ K ⟶ pullback (covariantMappingSimplexProjection A) j :=
  pullback.lift ((A.obj 0 ◁ j) ≫ covariantMappingSimplexInitialProductMap A) (snd (A.obj 0) K) (by
    rw [Category.assoc, covariantMappingSimplexInitialProductMap_projection]
    exact CartesianMonoidalCategory.whiskerLeft_snd _ _)

@[reassoc (attr := simp)]
theorem covariantMappingSimplexProductRestriction_fst {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    {K : SSet.{u}} (j : K ⟶ Δ[n]) :
    covariantMappingSimplexProductRestriction A j ≫ pullback.fst (covariantMappingSimplexProjection A) j =
      (A.obj 0 ◁ j) ≫ covariantMappingSimplexInitialProductMap A :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem covariantMappingSimplexProductRestriction_snd {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    {K : SSet.{u}} (j : K ⟶ Δ[n]) :
    covariantMappingSimplexProductRestriction A j ≫ pullback.snd (covariantMappingSimplexProjection A) j =
      snd (A.obj 0) K :=
  pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Gluing the initial product onto the restriction over a monic base containing
the face opposite zero gives the entire mapping simplex. -/
theorem isPushout_covariantMappingSimplex_of_face_zero_le_range {n : ℕ}
    (A : Fin (n + 2) ⥤ SSet.{u}) {K : SSet.{u}} (j : K ⟶ Δ[n + 1]) [Mono j]
    (hface : stdSimplex.face {0}ᶜ ≤ Subcomplex.range j) :
    IsPushout (covariantMappingSimplexProductRestriction A j) (A.obj 0 ◁ j)
      (pullback.fst (covariantMappingSimplexProjection A) j) (covariantMappingSimplexInitialProductMap A) := by
  let p := covariantMappingSimplexProjection A
  let b := covariantMappingSimplexInitialProductMap A
  let l := A.obj 0 ◁ j
  let t := covariantMappingSimplexProductRestriction A j
  let r := pullback.fst p j
  have square : IsPullback t l r b := by
    apply IsPullback.of_right _ (covariantMappingSimplexProductRestriction_fst A j)
      (IsPullback.of_hasPullback p j).flip
    simpa [t, l, b, p, covariantMappingSimplexInitialProductMap_projection] using
      isPullback_tensor_snd (A.obj 0) j
  change IsPushout t l r b
  apply IsPushout.of_forall_isPushout_app
  rintro ⟨⟨m⟩⟩
  let d := op ⦋m⦌
  let : Mono r := (IsPullback.of_hasPullback p j).mono_fst_of_mono
  let : Mono (r.app d) := (NatTrans.mono_iff_mono_app r).1 inferInstance d
  refine Types.isPushout_of_isPullback_of_mono' (square.app d) ?_ ?_
  · rw [Set.eq_univ_iff_forall]
    rintro ⟨f, x⟩
    let z := stdSimplex.objEquiv.{u}.symm f
    by_cases h : z ∈ (Subcomplex.range j).obj d
    · obtain ⟨w, hw⟩ := h
      left
      obtain ⟨y, hy, _⟩ := Types.exists_of_isPullback ((IsPullback.of_hasPullback p j).app d)
        ⟨f, x⟩ w hw.symm
      exact ⟨y, hy⟩
    · right
      have h₀ : f.toOrderHom 0 = 0 := by
        simpa only [z, Equiv.apply_symm_apply] using firstVertex_zero_of_outside_range hface z h
      let e := (initialFiberMap A (f.toOrderHom 0)).app d
      let : IsIso (initialFiberMap A (f.toOrderHom 0)) := initialFiberMap_isIso A h₀
      refine ⟨⟨inv e x, z⟩, ?_⟩
      change (⟨f, e (inv e x)⟩ : (covariantMappingSimplex A).obj d) = ⟨f, x⟩
      exact congrArg (Sigma.mk f) (ConcreteCategory.congr_hom (IsIso.inv_hom_id e) x)
  · rintro ⟨x, v⟩ ⟨y, w⟩ hv _ h
    have hbase : v = w := stdSimplex.objEquiv.injective (congrArg Sigma.fst h)
    subst w
    have houtside : v ∉ (Subcomplex.range j).obj d := by
      rintro ⟨w, hw⟩
      exact hv ⟨⟨x, w⟩, Prod.ext rfl hw⟩
    have h₀ := firstVertex_zero_of_outside_range hface v houtside
    let f := stdSimplex.objEquiv v
    let e := (initialFiberMap A (f.toOrderHom 0)).app d
    let : IsIso (initialFiberMap A (f.toOrderHom 0)) := initialFiberMap_isIso A h₀
    change (⟨f, e x⟩ : (covariantMappingSimplex A).obj d) = ⟨f, e y⟩ at h
    have same : e x = e y := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact Prod.ext ((mono_iff_injective e).1 inferInstance same) rfl

set_option backward.isDefEq.respectTransparency false in
/-- The first-coface gluing square with right arm the actual inclusion
of the mapping simplex of the tail diagram. -/
theorem isPushout_covariantMappingSimplex_firstCoface {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u}) :
    let δ := SimplexCategory.δ (0 : Fin (n + 2))
    let j := stdSimplex.map δ
    let e := (isPullback_covariantMappingSimplexMap A δ).isoPullback
    IsPushout (covariantMappingSimplexProductRestriction A j ≫ e.inv) (A.obj 0 ◁ j)
      (covariantMappingSimplexMap A δ) (covariantMappingSimplexInitialProductMap A) := by
  let δ := SimplexCategory.δ (0 : Fin (n + 2))
  let j := stdSimplex.map δ
  let e := (isPullback_covariantMappingSimplexMap A δ).isoPullback
  let : Mono j := by
    change Mono (stdSimplex.δ (0 : Fin (n + 2)))
    infer_instance
  have h := isPushout_covariantMappingSimplex_of_face_zero_le_range A j (by
    change _ ≤ Subcomplex.range (stdSimplex.δ 0)
    rw [stdSimplex.range_δ])
  change IsPushout (covariantMappingSimplexProductRestriction A j ≫ e.inv) (A.obj 0 ◁ j)
    (covariantMappingSimplexMap A δ) (covariantMappingSimplexInitialProductMap A)
  refine h.of_iso' (Iso.refl _) e (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_ (by simp)
  simpa only [Iso.refl_hom, Category.comp_id] using
    (isPullback_covariantMappingSimplexMap A δ).isoPullback_hom_fst

end LeanFormalizations.Quasicategories
