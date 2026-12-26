module

public import LeanFormalizations.Quasicategories.FinalObjects
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# A nerve map for nested subcomplexes with chosen final vertices

The map takes each stage to its chosen final vertex and carries every
chain into its largest stage. This is the stage containment used in
HTT Proposition 5.3.1.18.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {A : Type u} [PartialOrder A] {K : SSet.{u}}

private def Compatible (F : A → K.Subcomplex) (x : ∀ a, (F a : SSet.{u}) _⦋0⦌)
    {d : SimplexCategory} (a : (nerve A).obj (op d)) (k : K.obj (op d)) : Prop :=
  (∀ (e : SimplexCategory) (θ : e ⟶ d),
      K.map θ.op k ∈ (F (a.obj (θ.toOrderHom (Fin.last e.len)))).obj (op e)) ∧
  (∀ i : Fin (d.len + 1),
      K.map (SimplexCategory.const ⦋0⦌ d i).op k = (x (a.obj i)).val)

private theorem compatible_map {F : A → K.Subcomplex} {x : ∀ a, (F a : SSet.{u}) _⦋0⦌}
    {d e : SimplexCategory} {a : (nerve A).obj (op d)} {k : K.obj (op d)}
    (h : Compatible F x a k) (θ : e ⟶ d) :
    Compatible F x ((nerve A).map θ.op a) (K.map θ.op k) := by
  constructor
  · intro c f
    change K.map f.op (K.map θ.op k) ∈
      (F (a.obj (θ.toOrderHom (f.toOrderHom (Fin.last c.len))))).obj (op c)
    rw [← Functor.map_comp_apply, ← op_comp]
    exact h.1 c (f ≫ θ)
  · intro i
    change K.map (SimplexCategory.const ⦋0⦌ e i).op (K.map θ.op k) =
      (x (a.obj (θ.toOrderHom i))).val
    rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
    exact h.2 (θ.toOrderHom i)

private def compatibleSimplices (F : A → K.Subcomplex) (x : ∀ a, (F a : SSet.{u}) _⦋0⦌) :
    SSet.{u} where
  obj d := {p : (nerve A).obj d × K.obj d // Compatible F x p.1 p.2}
  map {d e} θ := ↾fun p ↦
    ⟨⟨(nerve A).map θ p.val.1, K.map θ p.val.2⟩, compatible_map p.property θ.unop⟩
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact Prod.ext (ConcreteCategory.congr_hom ((nerve A).map_id d) p.val.1)
      (ConcreteCategory.congr_hom (K.map_id d) p.val.2)
  map_comp θ ψ := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact Prod.ext (ConcreteCategory.congr_hom ((nerve A).map_comp θ ψ) p.val.1)
      (ConcreteCategory.congr_hom (K.map_comp θ ψ) p.val.2)

private def compatibleNerveProjection (F : A → K.Subcomplex)
    (x : ∀ a, (F a : SSet.{u}) _⦋0⦌) : compatibleSimplices F x ⟶ nerve A where
  app _ := ↾fun p ↦ p.val.1

private def compatibleTargetProjection (F : A → K.Subcomplex)
    (x : ∀ a, (F a : SSet.{u}) _⦋0⦌) : compatibleSimplices F x ⟶ K where
  app _ := ↾fun p ↦ p.val.2

private theorem nerve_app_obj {n : ℕ} {d : SimplexCategory} (b : Δ[n] ⟶ nerve A)
    (s : Δ[n].obj (op d)) (i : Fin (d.len + 1)) :
    (b.app (op d) s).obj i = (SSet.yonedaEquiv b).obj ((stdSimplex.objEquiv s).toOrderHom i) := by
  have h := SSet.yonedaEquiv_symm_app (SSet.yonedaEquiv b) s
  rw [Equiv.symm_apply_apply] at h
  exact congrArg (fun z : (nerve A).obj (op d) ↦ z.obj i) h

private theorem app_at_simplex {X : SSet.{u}} {n : ℕ} {d : SimplexCategory}
    (b : Δ[n] ⟶ X) (θ : d ⟶ ⦋n⦌) :
    b.app (op d) (stdSimplex.objEquiv.symm θ) = X.map θ.op (SSet.yonedaEquiv b) := by
  have h := SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv b) θ
  rwa [Equiv.symm_apply_apply] at h

private theorem vertex_value {F : A → K.Subcomplex} {x : ∀ a, (F a : SSet.{u}) _⦋0⦌}
    (p : (compatibleSimplices F x) _⦋0⦌) : p.val.2 = (x (p.val.1.obj 0)).val := by
  simpa using p.property.2 0

private theorem belongs_to_stage {F : A → K.Subcomplex} {x : ∀ a, (F a : SSet.{u}) _⦋0⦌}
    {d : SimplexCategory} (p : (compatibleSimplices F x).obj (op d)) :
    p.val.2 ∈ (F (p.val.1.obj (Fin.last d.len))).obj (op d) := by
  simpa using p.property.1 d (𝟙 d)

private theorem boundary_fill_at_last_stage (F : A → K.Subcomplex) (hF : Monotone F)
    (x : ∀ a, (F a : SSet.{u}) _⦋0⦌) (hx : ∀ a, IsFinal (F a) (x a))
    (n : ℕ) {t : (∂Δ[n + 1] : SSet.{u}) ⟶ compatibleSimplices F x} {b : Δ[n + 1] ⟶ nerve A}
    (sq : CommSq t (∂Δ[n + 1]).ι (compatibleNerveProjection F x) b) :
    ∃ g : Δ[n + 1] ⟶ (F ((SSet.yonedaEquiv b).obj (Fin.last (n + 1))) : SSet.{u}),
      (∂Δ[n + 1]).ι ≫ g ≫ (F ((SSet.yonedaEquiv b).obj (Fin.last (n + 1)))).ι =
        t ≫ compatibleTargetProjection F x := by
  let a := SSet.yonedaEquiv b
  let lastStage := a.obj (Fin.last (n + 1))
  let h := t ≫ compatibleTargetProjection F x
  have first {d : SimplexCategory} (s : (∂Δ[n + 1] : SSet.{u}).obj (op d)) :
      (t.app (op d) s).val.1 = b.app (op d) s.val := by
    have h := ConcreteCategory.congr_hom (congr_app sq.w (op d)) s
    exact h
  have hRange : Subcomplex.range h ≤ F lastStage := by
    intro d
    rintro _ ⟨s, rfl⟩
    have hmem := belongs_to_stage (t.app d s)
    rw [first s, nerve_app_obj] at hmem
    exact hF (a.monotone (Fin.le_last _)) _ hmem
  let boundaryMap := Subcomplex.lift h hRange
  have hVertex : boundaryMap.app (op ⦋0⦌) (boundaryLastVertex n) = x lastStage := by
    apply Subtype.ext
    change (t.app (op ⦋0⦌) (boundaryLastVertex n)).val.2 = (x lastStage).val
    rw [vertex_value, first, nerve_app_obj]
    rfl
  obtain ⟨g, hg⟩ := hx lastStage n boundaryMap hVertex
  exact ⟨g, by rw [← Category.assoc, hg, Subcomplex.lift_ι]⟩

private theorem compatible_of_filled_boundary {F : A → K.Subcomplex}
    {x : ∀ a, (F a : SSet.{u}) _⦋0⦌} {n : ℕ}
    {t : (∂Δ[n + 1] : SSet.{u}) ⟶ compatibleSimplices F x} {b : Δ[n + 1] ⟶ nerve A}
    (sq : CommSq t (∂Δ[n + 1]).ι (compatibleNerveProjection F x) b)
    (g : Δ[n + 1] ⟶ (F ((SSet.yonedaEquiv b).obj (Fin.last (n + 1))) : SSet.{u}))
    (hg : (∂Δ[n + 1]).ι ≫ g ≫ (F ((SSet.yonedaEquiv b).obj (Fin.last (n + 1)))).ι =
      t ≫ compatibleTargetProjection F x) :
    Compatible F x (SSet.yonedaEquiv b) (SSet.yonedaEquiv (g ≫ (F _).ι)) := by
  let a := SSet.yonedaEquiv b
  let D := F (a.obj (Fin.last (n + 1)))
  let k := g ≫ D.ι
  have alongBoundary {d : SimplexCategory} (θ : d ⟶ ⦋n + 1⦌)
      (hθ : ¬Function.Surjective θ.toOrderHom) :
      Compatible F x ((nerve A).map θ.op a) (K.map θ.op (SSet.yonedaEquiv k)) := by
    let s : (∂Δ[n + 1] : SSet.{u}).obj (op d) := ⟨stdSimplex.objEquiv.symm θ, hθ⟩
    have hFirst := ConcreteCategory.congr_hom (congr_app sq.w (op d)) s
    change (t.app (op d) s).val.1 = b.app (op d) (stdSimplex.objEquiv.symm θ) at hFirst
    have hSecond := ConcreteCategory.congr_hom (congr_app hg (op d)) s
    change k.app (op d) (stdSimplex.objEquiv.symm θ) = (t.app (op d) s).val.2 at hSecond
    rw [app_at_simplex] at hFirst hSecond
    rw [← hFirst, hSecond]
    exact (t.app (op d) s).property
  constructor
  · intro d θ
    by_cases hθ : Function.Surjective θ.toOrderHom
    · obtain ⟨i, hi⟩ := hθ (Fin.last (n + 1))
      have hLast : θ.toOrderHom (Fin.last d.len) = Fin.last (n + 1) :=
        le_antisymm (Fin.le_last _) (hi ▸ θ.toOrderHom.monotone (Fin.le_last i))
      rw [hLast, ← app_at_simplex]
      exact (g.app (op d) (stdSimplex.objEquiv.symm θ)).property
    · have h := alongBoundary θ hθ
      let p : (compatibleSimplices F x).obj (op d) := ⟨⟨_, _⟩, h⟩
      exact belongs_to_stage p
  · intro i
    let θ := SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i
    have hθ : ¬Function.Surjective θ.toOrderHom := by
      intro h
      have hf (j : Fin (n + 2)) : i = j := by
        obtain ⟨v, hv⟩ := h j
        exact hv
      have hLast := congrArg Fin.val ((hf 0).symm.trans (hf (Fin.last (n + 1))))
      simp at hLast
    let p : (compatibleSimplices F x) _⦋0⦌ := ⟨⟨_, _⟩, alongBoundary θ hθ⟩
    exact vertex_value p

private theorem compatible_hom_ext {F : A → K.Subcomplex}
    {x : ∀ a, (F a : SSet.{u}) _⦋0⦌} {X : SSet.{u}} {f g : X ⟶ compatibleSimplices F x}
    (h₁ : f ≫ compatibleNerveProjection F x = g ≫ compatibleNerveProjection F x)
    (h₂ : f ≫ compatibleTargetProjection F x = g ≫ compatibleTargetProjection F x) : f = g := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro s
  apply Subtype.ext
  have hFirst := ConcreteCategory.congr_hom (congr_app h₁ d) s
  have hSecond := ConcreteCategory.congr_hom (congr_app h₂ d) s
  exact Prod.ext hFirst hSecond

private theorem hasLift_of_boundary_data {F : A → K.Subcomplex}
    {x : ∀ a, (F a : SSet.{u}) _⦋0⦌} {n : ℕ}
    {t : (∂Δ[n] : SSet.{u}) ⟶ compatibleSimplices F x} {b : Δ[n] ⟶ nerve A}
    (sq : CommSq t (∂Δ[n]).ι (compatibleNerveProjection F x) b)
    {k : Δ[n] ⟶ K} (hk : (∂Δ[n]).ι ≫ k = t ≫ compatibleTargetProjection F x)
    (hp : Compatible F x (SSet.yonedaEquiv b) (SSet.yonedaEquiv k)) : sq.HasLift := by
  let p : (compatibleSimplices F x) _⦋n⦌ := ⟨⟨SSet.yonedaEquiv b, SSet.yonedaEquiv k⟩, hp⟩
  let l := SSet.yonedaEquiv.symm p
  have h₁ : l ≫ compatibleNerveProjection F x = b := by
    rw [SSet.yonedaEquiv_symm_comp]
    exact Equiv.symm_apply_apply _ _
  have h₂ : l ≫ compatibleTargetProjection F x = k := by
    rw [SSet.yonedaEquiv_symm_comp]
    exact Equiv.symm_apply_apply _ _
  refine CommSq.HasLift.mk' ⟨l, compatible_hom_ext ?_ ?_, h₁⟩
  · rw [Category.assoc, h₁, sq.w]
  · rw [Category.assoc, h₂, hk]

private theorem compatibleNerveProjection_rlp (F : A → K.Subcomplex) (hF : Monotone F)
    (x : ∀ a, (F a : SSet.{u}) _⦋0⦌) (hx : ∀ a, IsFinal (F a) (x a)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (compatibleNerveProjection F x) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  constructor
  intro t b sq
  cases n with
  | zero =>
    let a := SSet.yonedaEquiv b
    let k := (x (a.obj 0)).val
    have hInit : IsInitial (∂Δ[0] : SSet.{u}) := by
      rw [boundary_zero]
      exact Subcomplex.isInitialBot
    refine hasLift_of_boundary_data sq (k := SSet.const k) (hInit.hom_ext _ _) ?_
    rw [SSet.yonedaEquiv_const]
    constructor
    · intro d θ
      have hθ : θ.toOrderHom (Fin.last d.len) = 0 :=
        @Subsingleton.elim (Fin 1) inferInstance _ _
      rw [hθ]
      exact (F (a.obj 0)).map θ.op (x (a.obj 0)).property
    · intro i
      have hi : i = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
      subst i
      simp [k, a]
  | succ n =>
    obtain ⟨g, hg⟩ := boundary_fill_at_last_stage F hF x hx n sq
    exact hasLift_of_boundary_data sq hg (compatible_of_filled_boundary sq g hg)

/-- A monotone family of subcomplexes with chosen strongly final vertices defines
a map from the nerve of the indexing poset. The image of each simplex belongs to
its largest stage, and the image of each vertex is the chosen vertex there. -/
theorem exists_nerve_map_of_final_subcomplexes (F : A → K.Subcomplex) (hF : Monotone F)
    (x : ∀ a, (F a : SSet.{u}) _⦋0⦌) (hx : ∀ a, IsFinal (F a) (x a)) :
    ∃ j : nerve A ⟶ K,
      (∀ a : A, j.app (op ⦋0⦌) (.mk₀ a) = (x a).val) ∧
      ∀ (n : ℕ) (s : (nerve A) _⦋n⦌),
        j.app (op ⦋n⦌) s ∈ (F (s.obj (Fin.last n))).obj (op ⦋n⦌) := by
  let π := compatibleNerveProjection F x
  let sq : CommSq (initial.to (compatibleSimplices F x)) (initial.to (nerve A)) π
      (𝟙 (nerve A)) := ⟨initialIsInitial.hom_ext _ _⟩
  have h := compatibleNerveProjection_rlp F hF x hx (initial.to (nerve A)) inferInstance
  obtain ⟨l⟩ := (h.sq_hasLift sq).exists_lift
  have hFirst {d : SimplexCategory} (s : (nerve A).obj (op d)) :
      (l.l.app (op d) s).val.1 = s := by
    have he := ConcreteCategory.congr_hom (congr_app l.fac_right (op d)) s
    exact he
  refine ⟨l.l ≫ compatibleTargetProjection F x, ?_, ?_⟩
  · intro a
    have hVertex := vertex_value (l.l.app (op ⦋0⦌) (.mk₀ a))
    rw [hFirst (d := ⦋0⦌) (.mk₀ a)] at hVertex
    exact hVertex
  · intro n s
    have hStage := belongs_to_stage (l.l.app (op ⦋n⦌) s)
    rw [hFirst] at hStage
    exact hStage

end LeanFormalizations.Quasicategories
