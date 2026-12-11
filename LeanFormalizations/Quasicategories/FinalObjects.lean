module

public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne

/-!
# Analytic Quasicategory Track — Milestone 1: Final Objects in Functor Categories

Corresponds to the synthetic Rzk theorem `is-final-constant-is-final`
(`external/rzk-formalizations/src/categories/01-final-objects.rzk.md`): if `b` is final in
`B`, then the constant map `A ⟶ B` with value `b` is final in the internal hom (functor
quasicategory) `B^A = (ihom A).obj B`.

## Mathematical Definition and References

We define finality of a vertex `b : B _⦋0⦌` in a simplicial set `B` (`IsFinal B b`) by the
standard boundary-lifting condition: for every `n : ℕ` (dimension `n + 1 ≥ 1`) and every
morphism `f : ∂Δ[n + 1] ⟶ B` sending the final vertex `Fin.last (n + 1)` to `b`, there
exists an extension `g : Δ[n + 1] ⟶ B` with `∂Δ[n + 1].ι ≫ g = f`.

References:
- Jacob Lurie, *Higher Topos Theory*, Def. 1.2.12.1 & Prop. 1.2.12.4
- Kerodon, Tag 02E7 / Tag 02EA (Def. 4.6.7.1 & Prop. 4.6.7.11)
- André Joyal, *Quasi-categories and Kan complexes*, Def. 4.1

## Minimal Hypotheses

Just as in the synthetic Rzk proof `is-final-constant-is-final` (which assumes neither
Segalness of `A` nor of `B`), `isFinal_constFunctor` holds for arbitrary simplicial sets
`A B : SSet.{u}` without requiring `Quasicategory A` or `Quasicategory B`. When
`[Quasicategory B]` holds, Mathlib (`SSet.AnodyneExtensions.Inner.PushoutProduct`)
automatically provides `Quasicategory ((ihom A).obj B)`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

/-- Metadata record linking this analytic milestone to the OKF Bilingual Blueprint. -/
structure AnalyticMilestone where
  blueprintTopic : String
  syntheticRef : String
  model : String
  summary : String
  deriving Repr

/-- Milestone 1 specification mirroring `is-final-constant-is-final`. -/
def milestoneFinalConstantFunctor : AnalyticMilestone :=
  { blueprintTopic := "okf/blueprint/01-infty-categories-basics.md"
    syntheticRef := "is-final-constant-is-final"
    model := "Quasicategory (Mathlib SSet)"
    summary := "If b is final in B, the constant functor A → B at b is final in B^A." }

/-- The final vertex (`Fin.last (n + 1)`) of the boundary `∂Δ[n + 1]`. -/
def boundaryLastVertex (n : ℕ) : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), by
    rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    trivial⟩

/-- A vertex `b : B _⦋0⦌` of a simplicial set `B` is **final** (or terminal) if for every
`n : ℕ` (dimension `n + 1 ≥ 1`) and every morphism `f : ∂Δ[n + 1] ⟶ B` sending the final
vertex `Fin.last (n + 1)` to `b`, there exists an extension `g : Δ[n + 1] ⟶ B` satisfying
`∂Δ[n + 1].ι ≫ g = f`.

This matches Lurie HTT Prop. 1.2.12.4 and Kerodon Tag 02EA (equivalently, the slice
projection `B_{/b} ⟶ B` is a trivial Kan fibration). -/
def IsFinal (B : SSet.{u}) (b : B _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (f : (∂Δ[n + 1] : SSet.{u}) ⟶ B),
    f.app (op ⦋0⦌) (boundaryLastVertex n) = b →
    ∃ g : Δ[n + 1] ⟶ B, ∂Δ[n + 1].ι ≫ g = f

/-- A simplicial isomorphism carries a final vertex to a final vertex. -/
theorem IsFinal.map_iso {X Y : SSet.{u}} {x : X _⦋0⦌} (hx : IsFinal X x) (e : X ≅ Y) :
    IsFinal Y (e.hom.app (op ⦋0⦌) x) := by
  intro n f hf
  have hinv := ConcreteCategory.congr_hom (congr_app e.hom_inv_id (op ⦋0⦌)) x
  have ht : (f ≫ e.inv).app (op ⦋0⦌) (boundaryLastVertex n) = x := by
    change e.inv.app (op ⦋0⦌) (f.app (op ⦋0⦌) (boundaryLastVertex n)) = x
    rw [hf]
    exact hinv
  obtain ⟨g, hg⟩ := hx n (f ≫ e.inv) ht
  exact ⟨g ≫ e.hom, by rw [← Category.assoc, hg, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

private lemma map_const_zero_self {B : SSet.{u}} (b : B _⦋0⦌) :
    B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    ext i
    fin_cases i
    rfl
  rw [h, op_id, B.map_id]
  rfl

/-- The map from a standard one-simplex boundary with prescribed source and target vertices. -/
def boundaryOneOfVertices {X : SSet.{u}} (x y : X _⦋0⦌) :
    (∂Δ[1] : SSet.{u}) ⟶ X where
  app := fun ⟨⟨d⟩⟩ => ↾fun s =>
    if s.1 0 = 0 then X.map (⦋d⦌.const ⦋0⦌ 0).op x
    else X.map (⦋d⦌.const ⦋0⦌ 0).op y
  naturality := fun ⟨⟨d₁⟩⟩ ⟨⟨d₂⟩⟩ α => by
    ext ⟨s, hs⟩
    have hconst : ∀ j : Fin (d₁ + 1), s j = s 0 := by
      intro j
      rw [SSet.mem_boundary_iff_notMem_range] at hs
      obtain ⟨k, hk⟩ := hs
      have hne0 : (s 0).val ≠ k.val := fun h => hk ⟨0, Fin.ext h⟩
      have hnej : (s j).val ≠ k.val := fun h => hk ⟨j, Fin.ext h⟩
      apply Fin.ext
      omega
    have heq : (Δ[1].map α s) 0 = s 0 := by
      change s (α.unop.toOrderHom 0) = s 0
      exact hconst _
    dsimp
    rw [heq]
    split_ifs <;>
      · rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
        rfl

/-- Restriction to each boundary face gives its prescribed vertex. -/
theorem boundaryOneOfVertices_face {X : SSet.{u}}
    (x₀ x₁ : (Δ[0] : SSet.{u}) ⟶ X) (i : Fin 2) :
    SSet.boundary.ι i ≫ boundaryOneOfVertices (SSet.yonedaEquiv x₀) (SSet.yonedaEquiv x₁) =
      if i = 0 then x₁ else x₀ := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  fin_cases i
  · change ConcreteCategory.hom (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op)
        (SSet.yonedaEquiv x₁) = SSet.yonedaEquiv x₁
    exact map_const_zero_self _
  · change ConcreteCategory.hom (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op)
        (SSet.yonedaEquiv x₀) = SSet.yonedaEquiv x₀
    exact map_const_zero_self _

/-- A final vertex `b` in `B` admits a `1`-simplex (morphism) `x ⟶ b` from every vertex
`x : B _⦋0⦌`. -/
theorem IsFinal.exists_hom {B : SSet.{u}} {b : B _⦋0⦌} (hb : IsFinal B b) (x : B _⦋0⦌) :
    ∃ e : B _⦋1⦌, B.δ 1 e = x ∧ B.δ 0 e = b := by
  let f := boundaryOneOfVertices x b
  have hf : f.app (op ⦋0⦌) (boundaryLastVertex 0) = b := by
    change B.map (⦋0⦌.const ⦋0⦌ 0).op b = b
    exact map_const_zero_self b
  obtain ⟨g, hg⟩ := hb 0 f hf
  refine ⟨SSet.yonedaEquiv g, ?_, ?_⟩
  · have hδ1 : B.δ 1 (SSet.yonedaEquiv g) = g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) := by
      change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv g)).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 1)) = _
      rw [Equiv.symm_apply_apply]
      congr 1
      decide
    have h1 := ConcreteCategory.congr_hom (congr_app hg (op ⦋0⦌))
      ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by
        rw [SSet.boundary_obj_eq_univ 0 1 (by omega)]; trivial⟩
    have hfx : f.app (op ⦋0⦌) ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by
        rw [SSet.boundary_obj_eq_univ 0 1 (by omega)]; trivial⟩ = x := by
      change B.map (⦋0⦌.const ⦋0⦌ 0).op x = x
      exact map_const_zero_self x
    rw [hδ1, ← hfx]
    exact h1
  · have hδ0 : B.δ 0 (SSet.yonedaEquiv g) = g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) := by
      change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv g)).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0)) = _
      rw [Equiv.symm_apply_apply]
      congr 1
      decide
    have h0 := ConcreteCategory.congr_hom (congr_app hg (op ⦋0⦌)) (boundaryLastVertex 0)
    rw [hδ0, ← hf]
    exact h0

/-- The bijection between morphisms `A ⟶ B` of simplicial sets and `0`-simplices of the
internal hom `B^A = (ihom A).obj B`. -/
def homEquivIhomObj₀ (A B : SSet.{u}) : (A ⟶ B) ≃ ((ihom A).obj B) _⦋0⦌ :=
  MonoidalClosed.curryHomEquiv'.trans (SSet.unitHomEquiv ((ihom A).obj B))

/-- The `0`-simplex of the functor simplicial set `B^A = (ihom A).obj B` corresponding to
the constant map `SSet.const b : A ⟶ B`. -/
def constFunctorVertex (A : SSet.{u}) {B : SSet.{u}} (b : B _⦋0⦌) :
    ((ihom A).obj B) _⦋0⦌ :=
  homEquivIhomObj₀ A B (SSet.const b)

/-- General relative skeletal extension lemma for a final vertex `b : B _⦋0⦌`:
if `i : X ⟶ Y` is a monomorphism of simplicial sets that is surjective on `0`-simplices
and `f : X ⟶ B` sends the last vertex of every missing nondegenerate simplex of `Y` to `b`,
then `f` extends along `i` to a morphism `g : Y ⟶ B`. -/
theorem IsFinal.exists_extension_of_mono {X Y B : SSet.{u}} {b : B _⦋0⦌}
    (hb : IsFinal B b) (i : X ⟶ Y) [Mono i] (f : X ⟶ B)
    (h0 : Function.Surjective (i.app (op ⦋0⦌)))
    (hlast : ∀ (d : ℕ) (c : SSet.relativeCellComplexOfMono.Cell i (d + 1)),
      ∃ x₀ : X _⦋0⦌,
        i.app (op ⦋0⦌) x₀ =
          Y.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last (d + 1))).op c.simplex ∧
        f.app (op ⦋0⦌) x₀ = b) :
    ∃ g : Y ⟶ B, i ≫ g = f := by
  let rcc := SSet.relativeCellComplexOfMono i
  let isoBot : (SSet.skeletonOfMono i 0 : SSet.{u}) ≅ X :=
    SSet.Subcomplex.eqToIso (SSet.skeletonOfMono_zero i) ≪≫
      (asIso (SSet.Subcomplex.toRange i)).symm
  have hisoBot_inv_ι : isoBot.inv ≫ (SSet.skeletonOfMono i 0).ι = i := by
    dsimp [isoBot]
    simp
  -- Step function advancing a morphism `skeletonOfMono i d ⟶ B` to `skeletonOfMono i (d + 1) ⟶ B`.
  let advance : (d : ℕ) →
      (prev : { step : (SSet.skeletonOfMono i d : SSet.{u}) ⟶ B //
        isoBot.inv ≫ SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.zero_le d)) ≫
          step = f }) →
      { next : (SSet.skeletonOfMono i (d + 1) : SSet.{u}) ⟶ B //
        SSet.relativeCellComplexOfMono.r i d ≫ next = prev.1 ∧
        isoBot.inv ≫ SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.zero_le (d + 1))) ≫
          next = f } := fun d prev =>
    match d with
    | 0 =>
      let hempty : IsEmpty (SSet.relativeCellComplexOfMono.Cell i 0) :=
        ⟨fun c => c.notMem (h0 c.simplex)⟩
      let next : (SSet.skeletonOfMono i 1 : SSet.{u}) ⟶ B :=
        (SSet.relativeCellComplexOfMono.isPushout i 0).desc prev.1
          (Sigma.desc fun c => (hempty.false c).elim)
          (by ext c)
      have hdesc : SSet.relativeCellComplexOfMono.r i 0 ≫ next = prev.1 :=
        (SSet.relativeCellComplexOfMono.isPushout i 0).inl_desc _ _ _
      ⟨next, hdesc, by
        have hcomp : SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.zero_le 1)) =
            SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.zero_le 0)) ≫
              SSet.relativeCellComplexOfMono.r i 0 := rfl
        rw [hcomp, Category.assoc, hdesc, prev.2]⟩
    | d + 1 =>
      have hcell : ∀ c : SSet.relativeCellComplexOfMono.Cell i (d + 1),
          ∃ ψ : Δ[d + 1] ⟶ B,
            ∂Δ[d + 1].ι ≫ ψ = c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i (d + 1) ≫
              prev.1 := by
        intro c
        apply hb d (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i (d + 1) ≫ prev.1)
        obtain ⟨x₀, hx₀_eq, hx₀_f⟩ := hlast d c
        let z : (SSet.skeletonOfMono i (d + 1) : SSet.{u}) _⦋0⦌ :=
          (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i (d + 1)).app (op ⦋0⦌)
            (boundaryLastVertex d)
        let w : (SSet.skeletonOfMono i (d + 1) : SSet.{u}) _⦋0⦌ :=
          (isoBot.inv ≫
            SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.zero_le (d + 1)))).app
              (op ⦋0⦌) x₀
        have hzw : z = w := by
          apply Subtype.ext
          have hz : z.val =
              (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i (d + 1) ≫
                (SSet.skeletonOfMono i (d + 1)).ι).app (op ⦋0⦌) (boundaryLastVertex d) := rfl
          have hw : w.val = i.app (op ⦋0⦌) x₀ := by
            have hwi : isoBot.inv ≫
                SSet.Subcomplex.homOfLE
                  ((SSet.skeletonOfMono i).monotone (Nat.zero_le (d + 1))) ≫
                (SSet.skeletonOfMono i (d + 1)).ι = i := by
              rw [SSet.Subcomplex.homOfLE_ι, hisoBot_inv_ι]
            exact ConcreteCategory.congr_hom (congr_app hwi (op ⦋0⦌)) x₀
          rw [hz, hw, hx₀_eq]
          rw [SSet.relativeCellComplexOfMono.Cell.ι_t_ι_eq_ι_l_b_ι,
            SSet.relativeCellComplexOfMono.Cell.ι_b_ι]
          rfl
        change prev.1.app (op ⦋0⦌) z = b
        rw [hzw]
        have hf_app := ConcreteCategory.congr_hom (congr_app prev.2 (op ⦋0⦌)) x₀
        simpa [w, hx₀_f] using hf_app
      let next : (SSet.skeletonOfMono i (d + 2) : SSet.{u}) ⟶ B :=
        (SSet.relativeCellComplexOfMono.isPushout i (d + 1)).desc prev.1
          (Sigma.desc fun c => (hcell c).choose)
          (by
            ext c : 1
            rw [SSet.relativeCellComplexOfMono.Cell.ι_l_assoc, Sigma.ι_comp_desc]
            exact ((hcell c).choose_spec).symm)
      have hdesc : SSet.relativeCellComplexOfMono.r i (d + 1) ≫ next = prev.1 :=
        (SSet.relativeCellComplexOfMono.isPushout i (d + 1)).inl_desc _ _ _
      ⟨next, hdesc, by
        have hcomp : SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.zero_le (d + 2))) =
            SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.zero_le (d + 1))) ≫
              SSet.relativeCellComplexOfMono.r i (d + 1) := rfl
        rw [hcomp, Category.assoc, hdesc, prev.2]⟩
  let build : (d : ℕ) →
      { step : (SSet.skeletonOfMono i d : SSet.{u}) ⟶ B //
        isoBot.inv ≫ SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.zero_le d)) ≫
          step = f } :=
    Nat.rec
      ⟨isoBot.hom ≫ f, by
        change isoBot.inv ≫ 𝟙 _ ≫ isoBot.hom ≫ f = f
        simp⟩
      (fun d prev => ⟨(advance d prev).1, (advance d prev).2.2⟩)
  have hbuild_step : ∀ d : ℕ,
      SSet.relativeCellComplexOfMono.r i d ≫ (build (d + 1)).1 = (build d).1 :=
    fun d => (advance d (build d)).2.1
  have hbuild_le : ∀ {m n : ℕ} (h : m ≤ n),
      SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone h) ≫ (build n).1 = (build m).1 := by
    intro m n h
    induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp h
      change 𝟙 _ ≫ (build 0).1 = (build 0).1
      exact Category.id_comp _
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · change 𝟙 _ ≫ (build (n + 1)).1 = (build (n + 1)).1
        exact Category.id_comp _
      · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
        have hcomp : SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone h) =
            SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone hle) ≫
              SSet.relativeCellComplexOfMono.r i n := rfl
        rw [hcomp, Category.assoc, hbuild_step n, ih hle]
  let cocone : Cocone rcc.F :=
    { pt := B
      ι :=
        { app := fun d => (build d).1
          naturality := fun m n h => by
            change SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (leOfHom h)) ≫
              (build n).1 = (build m).1 ≫ 𝟙 B
            rw [Category.comp_id]
            exact hbuild_le (leOfHom h) } }
  let g : Y ⟶ B := rcc.isColimit.desc cocone
  refine ⟨g, ?_⟩
  have hfac0 : (SSet.skeletonOfMono i 0).ι ≫ g = (build 0).1 := rcc.isColimit.fac cocone 0
  have hbuild0 : (build 0).1 = isoBot.hom ≫ f := rfl
  calc
    i ≫ g = (isoBot.inv ≫ (SSet.skeletonOfMono i 0).ι) ≫ g := by rw [hisoBot_inv_ι]
    _ = isoBot.inv ≫ ((SSet.skeletonOfMono i 0).ι ≫ g) := by rw [Category.assoc]
    _ = isoBot.inv ≫ (build 0).1 := by rw [hfac0]
    _ = isoBot.inv ≫ (isoBot.hom ≫ f) := by rw [hbuild0]
    _ = f := by simp

private lemma mono_whiskerLeft_boundary_ι (A : SSet.{u}) (n : ℕ) :
    Mono (A ◁ ∂Δ[n + 1].ι) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  rintro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ h
  have h1 : a₁ = a₂ := congr_arg Prod.fst h
  have h2 : s₁.1 = s₂.1 := congr_arg Prod.snd h
  exact Prod.ext h1 (Subtype.ext h2)

/-- **Milestone 1 (Analytic Quasicategory Track)**:
If `b` is a final vertex in a simplicial set `B`, then for any simplicial set `A`,
the constant map `A ⟶ B` with value `b` (viewed as a `0`-simplex of `B^A = (ihom A).obj B`)
is final in `B^A`.

Corresponds to the synthetic Rzk theorem `is-final-constant-is-final`
(`external/rzk-formalizations/src/categories/01-final-objects.rzk.md`). -/
theorem isFinal_constFunctor (A : SSet.{u}) {B : SSet.{u}} {b : B _⦋0⦌}
    (hb : IsFinal B b) :
    IsFinal ((ihom A).obj B) (constFunctorVertex A b) := by
  intro n φ hφ
  have : Mono (A ◁ ∂Δ[n + 1].ι) := mono_whiskerLeft_boundary_ι A n
  -- Step 1: Uncurrying `φ : ∂Δ[n + 1] ⟶ B^A` sends `(a, boundaryLastVertex n)` to `b`.
  let v : 𝟙_ SSet.{u} ⟶ (∂Δ[n + 1] : SSet.{u}) :=
    (SSet.unitHomEquiv (∂Δ[n + 1] : SSet.{u})).symm (boundaryLastVertex n)
  have hv0 : v.app (op ⦋0⦌) PUnit.unit = boundaryLastVertex n :=
    (SSet.unitHomEquiv (∂Δ[n + 1] : SSet.{u})).apply_symm_apply (boundaryLastVertex n)
  have hvφ : v ≫ φ = MonoidalClosed.curry' (SSet.const (X := A) b) := by
    apply (SSet.unitHomEquiv ((ihom A).obj B)).injective
    change φ.app (op ⦋0⦌) (v.app (op ⦋0⦌) PUnit.unit) = constFunctorVertex A b
    rw [hv0, hφ]
  have huncurry_v : (A ◁ v) ≫ MonoidalClosed.uncurry φ = SSet.const (X := A ⊗ 𝟙_ SSet.{u}) b := by
    rw [← MonoidalClosed.uncurry_natural_left, hvφ]
    change MonoidalClosed.uncurry (MonoidalClosed.curry ((ρ_ A).hom ≫ SSet.const (X := A) b)) = _
    rw [MonoidalClosed.uncurry_curry, SSet.comp_const]
  have huncurry_last : ∀ a : A _⦋0⦌,
      (MonoidalClosed.uncurry φ).app (op ⦋0⦌) ⟨a, boundaryLastVertex n⟩ = b := by
    intro a
    have h := congr($(huncurry_v).app (op ⦋0⦌) ⟨a, PUnit.unit⟩)
    have hlhs : ((A ◁ v) ≫ MonoidalClosed.uncurry φ).app (op ⦋0⦌) ⟨a, PUnit.unit⟩ =
        (MonoidalClosed.uncurry φ).app (op ⦋0⦌) ⟨a, boundaryLastVertex n⟩ := by
      change (MonoidalClosed.uncurry φ).app (op ⦋0⦌) ⟨a, v.app (op ⦋0⦌) PUnit.unit⟩ = _
      rw [hv0]
    have hrhs : (SSet.const (X := A ⊗ 𝟙_ SSet.{u}) b).app (op ⦋0⦌) ⟨a, PUnit.unit⟩ = b :=
      map_const_zero_self b
    rw [hlhs, hrhs] at h
    exact h
  -- Step 2: Apply the relative skeletal extension lemma to `A ◁ ∂Δ[n + 1].ι`.
  obtain ⟨g', hg'⟩ := hb.exists_extension_of_mono (A ◁ ∂Δ[n + 1].ι) (MonoidalClosed.uncurry φ)
    (fun ⟨a, s⟩ => by
      have hs : s ∈ (∂Δ[n + 1]).obj (op ⦋0⦌) := by
        rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
        trivial
      exact ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩)
    (fun d c => by
      rcases hcs : c.simplex with ⟨a, s⟩
      have hs_notMem : s ∉ (∂Δ[n + 1]).obj (op ⦋d + 1⦌) := by
        intro hs
        apply c.notMem
        refine ⟨⟨a, ⟨s, hs⟩⟩, ?_⟩
        rw [hcs]
        rfl
      -- Since `s ∉ ∂Δ[n + 1]`, `s : Fin (d + 2) →o Fin (n + 2)` is surjective, hence sends
      -- `Fin.last (d + 1)` to `Fin.last (n + 1)`.
      have hsurj : Function.Surjective (SSet.stdSimplex.asOrderHom s) := by
        by_contra hns
        exact hs_notMem hns
      obtain ⟨k, hk⟩ := hsurj (Fin.last (n + 1))
      have hlast_s : s (Fin.last (d + 1)) = Fin.last (n + 1) := by
        apply le_antisymm (Fin.le_last _)
        calc
          Fin.last (n + 1) = s k := hk.symm
          _ ≤ s (Fin.last (d + 1)) := SSet.stdSimplex.monotone_apply s (Fin.le_last k)
      let a₀ : A _⦋0⦌ :=
        A.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last (d + 1))).op a
      refine ⟨⟨a₀, boundaryLastVertex n⟩, ?_, huncurry_last a₀⟩
      apply Prod.ext
      · rfl
      · apply SSet.stdSimplex.ext
        intro j
        fin_cases j
        exact hlast_s.symm)
  -- Step 3: Curry the extension back to `Δ[n + 1] ⟶ (ihom A).obj B`.
  refine ⟨MonoidalClosed.curry g', ?_⟩
  rw [← MonoidalClosed.curry_natural_left, hg', MonoidalClosed.curry_uncurry]

/-- Quasicategory corollary: when `B` is a quasicategory, the functor simplicial set
`B^A = (ihom A).obj B` is a quasicategory (by Mathlib's pushout-product theorem for inner
anodyne extensions) and the constant functor at a final object `b` is final in `B^A`. -/
theorem isFinal_constFunctor_quasicategory (A : SSet.{u}) {B : SSet.{u}} [SSet.Quasicategory B]
    {b : B _⦋0⦌} (hb : IsFinal B b) :
    SSet.Quasicategory ((ihom A).obj B) ∧ IsFinal ((ihom A).obj B) (constFunctorVertex A b) :=
  ⟨inferInstance, isFinal_constFunctor A hb⟩

/-!
## Non-Trivial Witness Sanity Checks (`Δ[1]`)

We verify on the walking arrow `Δ[1]` (a non-discrete, non-terminal quasicategory) that:
1. Vertex `1` IS final in `Δ[1]` (`isFinal_stdSimplexOne_one`).
2. Vertex `0` is NOT final in `Δ[1]` (`not_isFinal_stdSimplexOne_zero`), confirming correct
   orientation and non-vacuity of `IsFinal`.
3. Applying `isFinal_constFunctor` to `A = Δ[1]`, `B = Δ[1]`, `b = 1` produces a concrete
   final object in the non-trivial functor quasicategory `Δ[1]^(Δ[1])`.
-/

/-- Witness sanity check (positive): vertex `1` is final in `Δ[1]`. -/
theorem isFinal_stdSimplexOne_one :
    IsFinal (Δ[1] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  intro n f hf
  let vtx : Fin (n + 2) → (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := fun k =>
    ⟨SSet.stdSimplex.obj₀Equiv.symm k, by
      rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
      trivial⟩
  let φfun : Fin (n + 2) → Fin 2 := fun k =>
    SSet.stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) (vtx k))
  have hmono : Monotone φfun := by
    intro j k hjk
    cases n with
    | zero =>
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
      rcases hfin2 j with rfl | rfl <;> rcases hfin2 k with rfl | rfl
      · exact le_rfl
      · have h1 : φfun 1 = 1 := by
          change (f.app (op ⦋0⦌) (boundaryLastVertex 0)) 0 = 1
          rw [hf]
          rfl
        rw [h1]
        exact Fin.le_last _
      · exact absurd hjk (by decide)
      · exact le_rfl
    | succ n =>
      let e : Δ[n + 2] _⦋1⦌ := SSet.stdSimplex.edge (n + 2) j k hjk
      have he : e ∈ (∂Δ[n + 2]).obj (op ⦋1⦌) := by
        rw [SSet.boundary_obj_eq_univ 1 (n + 2) (by omega)]
        trivial
      let fe : Δ[1] _⦋1⦌ := f.app (op ⦋1⦌) ⟨e, he⟩
      have h0 : fe 0 = φfun j := by
        have hnat := ConcreteCategory.congr_hom
          (f.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) ⟨e, he⟩
        exact (congr_arg (fun s : Δ[1] _⦋0⦌ => s 0) hnat).symm
      have h1 : fe 1 = φfun k := by
        have hnat := ConcreteCategory.congr_hom
          (f.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ⟨e, he⟩
        exact (congr_arg (fun s : Δ[1] _⦋0⦌ => s 0) hnat).symm
      rw [← h0, ← h1]
      exact SSet.stdSimplex.monotone_apply fe (by decide : (0 : Fin 2) ≤ 1)
  let φ : Fin (n + 2) →o Fin 2 := ⟨φfun, hmono⟩
  let g : Δ[n + 1] ⟶ (Δ[1] : SSet.{u}) := SSet.yonedaEquiv.symm (SSet.stdSimplex.objMk φ)
  refine ⟨g, ?_⟩
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  ext ⟨x, hx⟩ i
  have hnat : f.app (op ⦋0⦌)
      ((∂Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op ⟨x, hx⟩) =
      Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op (f.app (op ⦋d⦌) ⟨x, hx⟩) :=
    ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op) ⟨x, hx⟩
  have hval := congr_arg (fun s : Δ[1] _⦋0⦌ => (s 0).val) hnat
  have hx_vtx : (∂Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op ⟨x, hx⟩ =
      vtx (x i) := by
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro j
    fin_cases j
    rfl
  rw [hx_vtx] at hval
  exact hval

/-- Witness sanity check (negative / orientation check): vertex `0` is NOT final in `Δ[1]`. -/
theorem not_isFinal_stdSimplexOne_zero :
    ¬ IsFinal (Δ[1] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  intro h0
  obtain ⟨e, he1, he0⟩ := h0.exists_hom (SSet.stdSimplex.obj₀Equiv.symm 1)
  have hsrc : e 0 = 1 := by
    have h := congr_arg (fun s : Δ[1] _⦋0⦌ => s 0) he1
    exact h
  have htgt : e 1 = 0 := by
    have h := congr_arg (fun s : Δ[1] _⦋0⦌ => s 0) he0
    exact h
  have hle : e 0 ≤ e 1 := SSet.stdSimplex.monotone_apply e (by decide : (0 : Fin 2) ≤ 1)
  rw [hsrc, htgt] at hle
  exact absurd hle (by decide)

/-- Non-trivial application of `isFinal_constFunctor`: the constant functor at vertex `1`
is final in the functor simplicial set `Δ[1]^(Δ[1])`. -/
theorem isFinal_constFunctor_stdSimplexOne :
    IsFinal ((ihom (Δ[1] : SSet.{u})).obj Δ[1])
      (constFunctorVertex Δ[1] (SSet.stdSimplex.obj₀Equiv.symm 1)) :=
  isFinal_constFunctor Δ[1] isFinal_stdSimplexOne_one

end LeanFormalizations.Quasicategories
