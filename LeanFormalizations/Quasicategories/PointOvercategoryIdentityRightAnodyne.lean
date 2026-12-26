module

public import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
public import LeanFormalizations.Quasicategories.PointOvercategoryFinal

import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# The identity point of an arbitrary simplicial overcategory

[Cisinski, Corollary 4.3.8, printed p. 150](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=166),
with finality as in Remark 4.3.2.
The contraction is relative to the identity cone and uses only simplex
operators, for an arbitrary simplicial set.
-/

public section

open CategoryTheory AugmentedSimplexCategory MonoidalCategory Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

private abbrev tail {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ :=
  tensorHomOf f (𝟙 ⦋0⦌)

private theorem leftBlock {n : ℕ} (i : Fin (n + 1)) :
    (inl' ⦋n⦌ ⦋0⦌).toOrderHom i = i.castSucc := by
  apply Fin.ext
  rw [inl'_eval]
  rfl

private theorem rightBlock {n : ℕ} (i : Fin 1) :
    (inr' ⦋n⦌ ⦋0⦌).toOrderHom i = Fin.last (n + 1) := by
  rw [show i = 0 from Subsingleton.elim _ _]
  apply Fin.ext
  rw [inr'_eval]
  rfl

private theorem tail_cast {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (tail f).toOrderHom i.castSucc = (f.toOrderHom i).castSucc := by
  have h : inl' ⦋m⦌ ⦋0⦌ ≫ tail f = f ≫ inl' ⦋n⦌ ⦋0⦌ :=
    inl_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋n⦌)
      (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) f (𝟙 ⦋0⦌)
  have h' := SimplexCategory.congr_toOrderHom_apply h i
  change (tail f).toOrderHom ((inl' ⦋m⦌ ⦋0⦌).toOrderHom i) =
    (inl' ⦋n⦌ ⦋0⦌).toOrderHom (f.toOrderHom i) at h'
  simpa only [leftBlock] using h'

private theorem tail_last {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (tail f).toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1) := by
  have h : inr' ⦋m⦌ ⦋0⦌ ≫ tail f = (𝟙 ⦋0⦌) ≫ inr' ⦋n⦌ ⦋0⦌ :=
    inr_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋n⦌)
      (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) f (𝟙 ⦋0⦌)
  have h' := SimplexCategory.congr_toOrderHom_apply h 0
  change (tail f).toOrderHom ((inr' ⦋m⦌ ⦋0⦌).toOrderHom 0) =
    (inr' ⦋n⦌ ⦋0⦌).toOrderHom 0 at h'
  simpa only [rightBlock] using h'

private def cutFun {n : ℕ} (α : ⦋n⦌ ⟶ ⦋1⦌) : Fin (n + 2) → Fin (n + 2) :=
  Fin.lastCases (Fin.last (n + 1))
    (fun i ↦ if α.toOrderHom i = 0 then i.castSucc else Fin.last (n + 1))

private def cut {n : ℕ} (α : ⦋n⦌ ⟶ ⦋1⦌) : ⦋n + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom ⟨cutFun α, by
    intro i j hij
    cases j using Fin.lastCases with
    | last =>
      simpa only [cutFun, Fin.lastCases_last] using Fin.le_last (cutFun α i)
    | cast j =>
      cases i using Fin.lastCases with
      | last => exact (not_le_of_gt j.castSucc_lt_last hij).elim
      | cast i =>
        by_cases h : α.toOrderHom j = 0
        · have hij' : i ≤ j := Fin.castSucc_le_castSucc_iff.mp hij
          have hi : α.toOrderHom i = 0 :=
            Fin.le_zero_iff.mp (h ▸ α.toOrderHom.monotone hij')
          simpa only [cutFun, Fin.lastCases_castSucc, hi, h, ite_true] using hij
        · simpa only [cutFun, Fin.lastCases_castSucc, h, ite_false] using
            Fin.le_last (if α.toOrderHom i = 0 then i.castSucc else Fin.last (n + 1))⟩

private theorem cut_cast {n : ℕ} (α : ⦋n⦌ ⟶ ⦋1⦌) (i : Fin (n + 1)) :
    (cut α).toOrderHom i.castSucc =
      if α.toOrderHom i = 0 then i.castSucc else Fin.last (n + 1) := by
  change cutFun α i.castSucc = _
  exact Fin.lastCases_castSucc i

private theorem cut_last {n : ℕ} (α : ⦋n⦌ ⟶ ⦋1⦌) :
    (cut α).toOrderHom (Fin.last (n + 1)) = Fin.last (n + 1) := by
  change cutFun α (Fin.last (n + 1)) = _
  exact Fin.lastCases_last

private theorem cut_naturality {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (α : ⦋n⦌ ⟶ ⦋1⦌) :
    tail f ≫ cut α = cut (f ≫ α) ≫ tail f := by
  apply SimplexCategory.Hom.ext
  refine OrderHom.ext _ _ (funext fun i ↦ ?_)
  change (cut α).toOrderHom ((tail f).toOrderHom i) =
    (tail f).toOrderHom ((cut (f ≫ α)).toOrderHom i)
  cases i using Fin.lastCases with
  | last => simp only [tail_last, cut_last]
  | cast i =>
    rw [tail_cast, cut_cast, cut_cast]
    change (if α.toOrderHom (f.toOrderHom i) = 0 then (f.toOrderHom i).castSucc
      else Fin.last (n + 1)) = (tail f).toOrderHom
        (if α.toOrderHom (f.toOrderHom i) = 0 then i.castSucc else Fin.last (m + 1))
    by_cases h : α.toOrderHom (f.toOrderHom i) = 0 <;> simp [h, tail_cast, tail_last]

private theorem cut_zero {n : ℕ} (α : ⦋n⦌ ⟶ ⦋1⦌) (h : ∀ i, α.toOrderHom i = 0) :
    cut α = 𝟙 _ := by
  apply SimplexCategory.Hom.ext
  refine OrderHom.ext _ _ (funext fun i ↦ ?_)
  change (cut α).toOrderHom i = i
  cases i using Fin.lastCases with
  | last => exact cut_last α
  | cast i => simp only [cut_cast, h i, ite_true]

private theorem cut_one {n : ℕ} (α : ⦋n⦌ ⟶ ⦋1⦌) (h : ∀ i, α.toOrderHom i = 1) :
    cut α = SimplexCategory.const _ _ (Fin.last (n + 1)) := by
  apply SimplexCategory.Hom.ext
  refine OrderHom.ext _ _ (funext fun i ↦ ?_)
  change (cut α).toOrderHom i = Fin.last (n + 1)
  cases i using Fin.lastCases with
  | last => exact cut_last α
  | cast i => simp only [cut_cast, h i, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]


private abbrev P : SSet.{u} := Δ[0]

private noncomputable def joinCut {n : ℕ} (α : ⦋n⦌ ⟶ ⦋1⦌) :
    simplicialJoin (Δ[n] : SSet.{u}) P ⟶ simplicialJoin (Δ[n] : SSet.{u}) P :=
  (simplicialJoinStdIso n 0).hom ≫ stdSimplex.map (cut α) ≫ (simplicialJoinStdIso n 0).inv

private theorem joinCut_inr {n : ℕ} (α : ⦋n⦌ ⟶ ⦋1⦌) :
    simplicialJoinInr (Δ[n] : SSet.{u}) P ≫ joinCut α = simplicialJoinInr _ _ := by
  have h : inr' ⦋n⦌ ⦋0⦌ ≫ cut α = inr' ⦋n⦌ ⦋0⦌ := by
    apply SimplexCategory.Hom.ext_zero_left
    change (cut α).toOrderHom ((inr' ⦋n⦌ ⦋0⦌).toOrderHom 0) =
      (inr' ⦋n⦌ ⦋0⦌).toOrderHom 0
    rw [rightBlock, cut_last]
  rw [joinCut, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinStdIso_inr,
    ← Category.assoc, ← Functor.map_comp, h, ← simplicialJoinStdIso_inr,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem joinCut_zero {n : ℕ} (α : ⦋n⦌ ⟶ ⦋1⦌) (h : ∀ i, α.toOrderHom i = 0) :
    joinCut.{u} α = 𝟙 _ := by
  simp [joinCut, cut_zero α h]

private theorem joinCut_one {n : ℕ} (α : ⦋n⦌ ⟶ ⦋1⦌) (h : ∀ i, α.toOrderHom i = 1) :
    joinCut.{u} α = stdSimplex.isTerminalObj₀.from _ ≫ simplicialJoinInr (Δ[n] : SSet.{u}) P := by
  have hsplit : SimplexCategory.const ⦋n + 1⦌ ⦋n + 1⦌ (Fin.last (n + 1)) =
      SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0 ≫ inr' ⦋n⦌ ⦋0⦌ := by
    rw [SimplexCategory.const_comp, rightBlock]
    rfl
  rw [joinCut, cut_one α h, hsplit, Functor.map_comp]
  have hinr : stdSimplex.{u}.map (inr' ⦋n⦌ ⦋0⦌) ≫ (simplicialJoinStdIso n 0).inv =
      (simplicialJoinInr (Δ[n] : SSet.{u}) P) := by
    rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc, hinr]
  rw [← Category.assoc]
  congr 1

private theorem joinCut_natural {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (α : ⦋n⦌ ⟶ ⦋1⦌) :
    simplicialJoinBifunctor.map (stdSimplex.{u}.map f ×ₘ 𝟙 P) ≫ joinCut α =
      joinCut (f ≫ α) ≫ simplicialJoinBifunctor.map (stdSimplex.map f ×ₘ 𝟙 P) := by
  let k := simplicialJoinBifunctor.map (stdSimplex.{u}.map f ×ₘ 𝟙 P)
  let em := simplicialJoinStdIso.{u} m 0
  let en := simplicialJoinStdIso.{u} n 0
  have hn : k ≫ en.hom = em.hom ≫ stdSimplex.map (tail f) := by
    have hn' := simplicialJoinStdIso_naturality.{u} f (𝟙 ⦋0⦌)
    have hid : stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 P := CategoryTheory.Functor.map_id _ _
    simpa only [hid, k, en, em] using hn'
  have hi : em.inv ≫ k = stdSimplex.map (tail f) ≫ en.inv := by
    apply (cancel_epi em.hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  change k ≫ (en.hom ≫ stdSimplex.map (cut α) ≫ en.inv) =
    (em.hom ≫ stdSimplex.map (cut (f ≫ α)) ≫ em.inv) ≫ k
  calc
    _ = em.hom ≫ stdSimplex.map (tail f ≫ cut α) ≫ en.inv := by
      rw [← Category.assoc k, hn, Functor.map_comp]
      simp only [Category.assoc]
    _ = _ := by
      rw [cut_naturality, Functor.map_comp]
      simp only [Category.assoc, hi]

private noncomputable abbrev PointSlice {X : SSet.{u}} (x : X _⦋0⦌) : SSet.{u} :=
  leftJoinExtensions (SSet.const x : P ⟶ X)

private noncomputable def sliceCut {X : SSet.{u}} (x : X _⦋0⦌) {n : ℕ}
    (α : ⦋n⦌ ⟶ ⦋1⦌) (s : (PointSlice x) _⦋n⦌) : (PointSlice x) _⦋n⦌ :=
  let r : simplicialJoin (Δ[n] : SSet.{u}) P ⟶ X := s.right
  Under.homMk (joinCut α ≫ r) (by
    change simplicialJoinInr (Δ[n] : SSet.{u}) P ≫ joinCut α ≫ r = SSet.const x
    rw [← Category.assoc, joinCut_inr]
    exact Under.w s)

private theorem const_identity_right {X : SSet.{u}} (x : X _⦋0⦌) {n : ℕ}
    (s : (PointSlice x) _⦋n⦌) :
    ((SSet.const (X := PointSlice x) (pointOvercategoryIdentity x)).app _ s).right =
      SSet.const x := by
  change simplicialJoinBifunctor.map
      (stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ×ₘ 𝟙 P) ≫
        (pointOvercategoryIdentity x).right = _
  rw [pointOvercategoryIdentity_right]
  rfl

private noncomputable def sliceIdentityHomotopy {X : SSet.{u}} (x : X _⦋0⦌) :
    PointSlice x ⊗ Δ[1] ⟶ PointSlice x where
  app n := ↾fun s ↦ sliceCut x (stdSimplex.objEquiv s.2) s.1
  naturality {n m} f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨s, α⟩
    let r : simplicialJoin (Δ[n.unop.len] : SSet.{u}) P ⟶ X := s.right
    apply Under.UnderMorphism.ext
    change joinCut (f.unop ≫ stdSimplex.objEquiv α) ≫
        (simplicialJoinBifunctor.map (stdSimplex.map f.unop ×ₘ 𝟙 P) ≫ r) =
      simplicialJoinBifunctor.map (stdSimplex.map f.unop ×ₘ 𝟙 P) ≫
        (joinCut (stdSimplex.objEquiv α) ≫ r)
    rw [← Category.assoc, ← joinCut_natural, Category.assoc]

private noncomputable def sliceIdentityHomotopy_relative {X : SSet.{u}} (x : X _⦋0⦌) :
    (SSet.RelativeMorphism.ofSimplex₀ (𝟙 (PointSlice x)) (pointOvercategoryIdentity x)
      (pointOvercategoryIdentity x) rfl).Homotopy
      (SSet.RelativeMorphism.const (y := pointOvercategoryIdentity x)) := by
  refine ⟨sliceIdentityHomotopy x, ?_, ?_, ?_⟩
  · apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro s
    let r : simplicialJoin (Δ[n.unop.len] : SSet.{u}) P ⟶ X := s.right
    let z : (Δ[1] : SSet.{u}).obj n :=
      (SSet.const (X := PointSlice x) (stdSimplex.obj₀Equiv.symm 0)).app n s
    have hz : ∀ i, (stdSimplex.objEquiv z).toOrderHom i = 0 :=
      fun i ↦ SSet.ι₀_app_snd_apply s i
    apply Under.UnderMorphism.ext
    change joinCut (stdSimplex.objEquiv z) ≫ r = r
    exact (congrArg (· ≫ r) (joinCut_zero _ hz)).trans (Category.id_comp r)
  · apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro s
    let r : simplicialJoin (Δ[n.unop.len] : SSet.{u}) P ⟶ X := s.right
    have hw : simplicialJoinInr (Δ[n.unop.len] : SSet.{u}) P ≫ r = SSet.const x := Under.w s
    let z : (Δ[1] : SSet.{u}).obj n :=
      (SSet.const (X := PointSlice x) (stdSimplex.obj₀Equiv.symm 1)).app n s
    have hz : ∀ i, (stdSimplex.objEquiv z).toOrderHom i = 1 :=
      fun i ↦ SSet.ι₁_app_snd_apply s i
    apply Under.UnderMorphism.ext
    change joinCut (stdSimplex.objEquiv z) ≫ r =
      ((SSet.const (X := PointSlice x) (pointOvercategoryIdentity x)).app n s).right
    rw [joinCut_one _ hz, const_identity_right, Category.assoc, hw]
    exact SSet.comp_const _ _
  · rw [SSet.const_comp, SSet.comp_const]
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨s, α⟩
    apply Under.UnderMorphism.ext
    change joinCut (stdSimplex.objEquiv α) ≫ s.val.right =
      ((SSet.const (X := PointSlice x) (pointOvercategoryIdentity x)).app n s.val).right
    rw [const_identity_right]
    have hs : (SSet.const (X := PointSlice x) (pointOvercategoryIdentity x)).app n s.val = s.val := by
      obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ s.val).1 s.property
      change (PointSlice x).map f.op (pointOvercategoryIdentity x) = s.val at hf
      have e : f = n.unop.const ⦋0⦌ 0 := Subsingleton.elim _ _
      rw [e] at hf
      exact hf
    have hr : s.val.right = SSet.const x := by
      rw [← hs, const_identity_right]
    rw [hr]
    rfl

/-- The identity vertex of the actual point overcategory of any simplicial set
includes by a right anodyne map (Cisinski Corollary 4.3.8). -/
theorem rightAnodyneExtensions_pointOvercategoryIdentity {X : SSet.{u}} (x : X _⦋0⦌) :
    rightAnodyneExtensions (SSet.const (X := (Δ[0] : SSet.{u})) (pointOvercategoryIdentity x)) :=
  rightAnodyneExtensions_of_pointedContraction (sliceIdentityHomotopy_relative x)

end LeanFormalizations.Quasicategories
