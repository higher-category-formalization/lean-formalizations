module

public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace

/-!
# Vertex replacements and inner horns

The vertex test in [Hebestreit–Heuts–Ruit, Proposition 5.6](https://arxiv.org/pdf/2111.00069#page=27)
uses the final-segment face as a left-fibrant replacement of a vertex of a standard simplex.
Here both the point into that face and its point after pullback along an inner horn are left
anodyne. The initial vertex gives the whole horn, whereas the final segment at a positive
vertex already lies inside the horn.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

private abbrev tailVertices {n : ℕ} (a : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (a ≤ ·)

/-- The face of a standard simplex on the vertices greater than or equal to `a`. -/
@[expose] def simplexTail {n : ℕ} (a : Fin (n + 1)) : (Δ[n] : SSet.{u}).Subcomplex :=
  stdSimplex.face (Finset.univ.filter (a ≤ ·))

private def tailOrderIso {n : ℕ} (a : Fin (n + 1)) :
    Fin (n - a.val + 1) ≃o tailVertices a where
  toFun j := ⟨⟨a.val + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change a.val ≤ a.val + j.val
    omega⟩⟩
  invFun j := ⟨j.val.val - a.val, by omega⟩
  left_inv j := Fin.ext (by simp)
  right_inv j := by
    apply Subtype.ext (Fin.ext ?_)
    have h : a.val ≤ j.val.val := (Finset.mem_filter.mp j.property).2
    change a.val + (j.val.val - a.val) = j.val.val
    omega
  map_rel_iff' := by
    intro j k
    change a.val + j.val ≤ a.val + k.val ↔ j.val ≤ k.val
    omega

/-- The tail face is the standard simplex starting at its first vertex `a`. -/
def simplexTailIso {n : ℕ} (a : Fin (n + 1)) :
    (Δ[n - a.val] : SSet.{u}) ≅ (simplexTail a).toSSet :=
  stdSimplex.isoOfRepresentableBy (stdSimplex.faceRepresentableBy _ _ (tailOrderIso a))

/-- The original vertex, viewed as the first vertex of the tail face. -/
def simplexTailPoint {n : ℕ} (a : Fin (n + 1)) : (Δ[0] : SSet.{u}) ⟶ (simplexTail a).toSSet :=
  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n - a.val⦌ 0) ≫ (simplexTailIso a).hom

@[reassoc (attr := simp)]
theorem simplexTailPoint_ι {n : ℕ} (a : Fin (n + 1)) :
    simplexTailPoint.{u} a ≫ (simplexTail a).ι =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a) := by
  let t : ⦋n - a.val⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk
    ((OrderHom.Subtype.val _).comp (tailOrderIso a).toOrderEmbedding.toOrderHom)
  have h : (simplexTailIso.{u} a).hom ≫ (simplexTail a).ι = stdSimplex.map t := rfl
  rw [simplexTailPoint, Category.assoc, h, ← Functor.map_comp]
  apply congrArg stdSimplex.map
  apply SimplexCategory.Hom.ext_zero_left
  exact Fin.ext (by simp [t, tailOrderIso])

/-- The vertex inclusion is left anodyne in its tail face. -/
theorem leftAnodyneExtensions_simplexTailPoint {n : ℕ} (a : Fin (n + 1)) :
    leftAnodyneExtensions (simplexTailPoint.{u} a) :=
  leftFibrations.llp.comp_mem _ _ (leftAnodyneExtensions_initialVertex _) (leftFibrations.llp.of_isIso _)

/-- The face on a final segment is a left fibration over the standard simplex.
A simplex whose first vertex lies in the final segment lies entirely in it. -/
theorem leftFibrations_simplexTail {n : ℕ} (a : Fin (n + 1)) :
    leftFibrations (simplexTail.{u} a).ι := by
  rintro _ _ _ @⟨m, i, hi⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  let v : (Λ[m + 1, i] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm 0, by
      apply (mem_horn_iff_notMem_range _ i).2
      refine ⟨Fin.last (m + 1), hi.ne', ?_⟩
      rintro ⟨j, hj⟩
      have e := congrArg Fin.val hj
      change (0 : ℕ) = m + 1 at e
      omega⟩
  have hgv : g.app (op ⦋0⦌) v.val ∈ (simplexTail a).obj (op ⦋0⦌) := by
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) v
    change (f.app (op ⦋0⦌) v).val = g.app (op ⦋0⦌) v.val at hv
    rw [← hv]
    exact (f.app (op ⦋0⦌) v).property
  have h0 : a ≤ SSet.yonedaEquiv g 0 := by
    change g.app (op ⦋0⦌) v.val ∈ (stdSimplex.face (tailVertices a)).obj (op ⦋0⦌) at hgv
    rw [stdSimplex.mem_face_iff] at hgv
    have hmin := (Finset.mem_filter.mp (hgv 0)).2
    have he := yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv g)
      (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0)
    rw [Equiv.symm_apply_apply] at he
    exact hmin.trans_eq (congrArg (fun x : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ x 0) he)
  have hx : SSet.yonedaEquiv g ∈ (simplexTail a).obj (op ⦋m + 1⦌) := by
    change _ ∈ (stdSimplex.face (tailVertices a)).obj (op ⦋m + 1⦌)
    rw [stdSimplex.mem_face_iff]
    intro j
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      h0.trans (stdSimplex.monotone_apply _ (Fin.zero_le j))⟩
  let l : (Δ[m + 1] : SSet.{u}) ⟶ (simplexTail a).toSSet := SSet.yonedaEquiv.symm ⟨_, hx⟩
  have hl : l ≫ (simplexTail a).ι = g := by
    apply SSet.yonedaEquiv.injective
    rw [← Subcomplex.yonedaEquiv_coe, Equiv.apply_symm_apply]
  refine CommSq.HasLift.mk' ⟨l, ?_, hl⟩
  apply (cancel_mono (simplexTail a).ι).1
  rw [Category.assoc, hl, sq.w]

/-- The initial vertex inclusion into a left horn is left anodyne. -/
theorem exists_leftAnodyneExtensions_hornInitialVertex {n : ℕ} (i : Fin (n + 2))
    (hi : i < Fin.last (n + 1)) :
    ∃ j : (Δ[0] : SSet.{u}) ⟶ Λ[n + 1, i], leftAnodyneExtensions j ∧
      j ≫ (horn (n + 1) i).ι = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) := by
  cases i using Fin.cases with
  | zero =>
      let e := prefixPointJoinBoundaryIso.{u} n
      refine ⟨simplicialJoinInl Δ[0] ∂Δ[n] ≫ e.hom,
        leftFibrations.llp.comp_mem _ _ (leftAnodyneExtensions_simplicialJoinInl_point _)
          (leftFibrations.llp.of_isIso _), ?_⟩
      rw [Category.assoc, prefixPointJoinBoundaryIso_hom_ι, ← Category.assoc,
        simplicialJoinInl_naturality, Category.id_comp, prefixPointJoinStdIso_point]
  | succ i =>
      cases n with
      | zero =>
          change i.val + 1 < 1 at hi
          omega
      | succ n =>
          have h : i < Fin.last (n + 1) := by
            change i.val + 1 < n + 2 at hi
            change i.val < n + 1
            omega
          have hh : leftAnodyneExtensions (horn (n + 1) i).ι := by
            intro E B p hp
            exact hp _ (.intro i h)
          have hglue : leftAnodyneExtensions (prefixPointJoinHornToHorn.{u} i) :=
            leftFibrations.llp.of_isPushout (prefixPointJoinHorn_isPushout i) hh
          refine ⟨simplicialJoinInl Δ[0] Λ[n + 1, i] ≫ prefixPointJoinHornToHorn i,
            leftFibrations.llp.comp_mem _ _ (leftAnodyneExtensions_simplicialJoinInl_point _) hglue, ?_⟩
          rw [Category.assoc, prefixPointJoinHornToHorn_ι, ← Category.assoc,
            simplicialJoinInl_naturality, Category.id_comp, prefixPointJoinStdIso_point]

/-- The point in the vertex replacement remains left anodyne after pullback
along an inner horn. The lift projects to the original point into the tail. -/
theorem exists_leftAnodyneExtensions_simplexTailPoint_pullback_innerHorn {n : ℕ}
    (i a : Fin (n + 2)) (hi₀ : 0 < i) (hi₁ : i < Fin.last (n + 1)) :
    ∃ j : (Δ[0] : SSet.{u}) ⟶ pullback (simplexTail a).ι (horn (n + 1) i).ι,
      leftAnodyneExtensions j ∧ j ≫ pullback.fst _ _ = simplexTailPoint a ∧
      j ≫ pullback.snd _ _ ≫ (horn (n + 1) i).ι =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ a) := by
  suffices ∃ j : (Δ[0] : SSet.{u}) ⟶ pullback (simplexTail a).ι (horn (n + 1) i).ι,
      leftAnodyneExtensions j ∧ j ≫ pullback.fst _ _ = simplexTailPoint a by
    obtain ⟨j, hj, hp⟩ := this
    refine ⟨j, hj, hp, ?_⟩
    rw [← pullback.condition, ← Category.assoc, hp, simplexTailPoint_ι]
  by_cases ha : a = 0
  · subst a
    have ht : simplexTail.{u} (0 : Fin (n + 2)) = ⊤ := by
      change stdSimplex.face (tailVertices (0 : Fin (n + 2))) = ⊤
      rw [show tailVertices (0 : Fin (n + 2)) = Finset.univ by ext; simp, stdSimplex.face_univ]
    let : IsIso (simplexTail.{u} (0 : Fin (n + 2))).ι := by
      rw [ht]
      infer_instance
    obtain ⟨z, hz, hzi⟩ := exists_leftAnodyneExtensions_hornInitialVertex.{u} i hi₁
    let s := pullback.snd (simplexTail.{u} (0 : Fin (n + 2))).ι (horn (n + 1) i).ι
    let : IsIso s := inferInstanceAs (IsIso (pullback.snd _ _))
    refine ⟨z ≫ inv s, leftFibrations.llp.comp_mem _ _ hz (leftFibrations.llp.of_isIso _), ?_⟩
    apply (cancel_mono (simplexTail.{u} (0 : Fin (n + 2))).ι).1
    simp only [Category.assoc, pullback.condition]
    change z ≫ inv s ≫ s ≫ _ = _
    rw [IsIso.inv_hom_id_assoc, hzi, simplexTailPoint_ι]
  · have hle : simplexTail.{u} a ≤ horn (n + 1) i := by
      apply le_trans _ (face_le_horn 0 i (ne_of_lt hi₀))
      rw [simplexTail, stdSimplex.face_le_face_iff]
      intro b hb
      have hab := (Finset.mem_filter.mp hb).2
      simpa using (ne_of_gt ((Fin.pos_iff_ne_zero.mpr ha).trans_le hab))
    let T := (simplexTail.{u} a).toSSet
    let t := (simplexTail.{u} a).ι
    let h := (horn.{u} (n + 1) i).ι
    let e : T ⟶ pullback t h := pullback.lift (𝟙 T) (Subcomplex.homOfLE hle) (by simp [t, h])
    have he : e ≫ pullback.fst t h = 𝟙 T := pullback.lift_fst _ _ _
    have he' : pullback.fst t h ≫ e = 𝟙 _ := by
      apply pullback.hom_ext
      · calc
          (pullback.fst t h ≫ e) ≫ pullback.fst t h =
              pullback.fst t h ≫ e ≫ pullback.fst t h := Category.assoc _ _ _
          _ = pullback.fst t h ≫ 𝟙 T := congrArg (pullback.fst t h ≫ ·) he
          _ = pullback.fst t h := Category.comp_id _
          _ = 𝟙 _ ≫ pullback.fst t h := (Category.id_comp _).symm
      · apply (cancel_mono h).1
        rw [Category.assoc, Category.assoc, Category.id_comp]
        simp [e, t, h, pullback.condition]
    let : IsIso e := ⟨⟨pullback.fst t h, he, he'⟩⟩
    refine ⟨simplexTailPoint a ≫ e, leftFibrations.llp.comp_mem _ _
      (leftAnodyneExtensions_simplexTailPoint a) (leftFibrations.llp.of_isIso _), ?_⟩
    rw [Category.assoc, he, Category.comp_id]

end LeanFormalizations.Quasicategories
