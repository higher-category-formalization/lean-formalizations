module

public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Kan fibrations with simplicial homotopy inverses

First adjust an inverse to a strict section by lifting the homotopy on
the base. Fill a first outer two-horn in a Kan function space to get a
homotopy from the resulting composite to the identity. Another lift in
a function space makes this homotopy constant over the base. Extending
the strict section along the initial-endpoint prism then solves every
monomorphism lifting problem.

[HTT Proposition 2.1.3.1 proof](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L486-L500)
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet
open LeanFormalizations.CompleteSegalSpaces (anodyneExtensions_initialVertexStdSimplexOne)

private abbrev degeneracyOne : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.map (SimplexCategory.σ (1 : Fin 2))

private abbrev degeneracyZero : (Δ[1] : SSet.{u}) ⟶ Δ[0] :=
  stdSimplex.map (SimplexCategory.σ (0 : Fin 1))

private theorem δ₂_degeneracyOne :
    stdSimplex.δ.{u} (2 : Fin 3) ≫ degeneracyOne = 𝟙 _ := by
  change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
    stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 _
  rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_succ' (by decide)]
  exact stdSimplex.map_id ⦋1⦌

private theorem δ₁_degeneracyOne :
    stdSimplex.δ.{u} (1 : Fin 3) ≫ degeneracyOne = 𝟙 _ := by
  change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
    stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 _
  rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_self' (by decide)]
  exact stdSimplex.map_id ⦋1⦌

private theorem δ₀_degeneracyOne :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ degeneracyOne =
      degeneracyZero ≫ stdSimplex.δ (0 : Fin 2) := by
  change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
    stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
      stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  fin_cases j <;> decide

private theorem first_vertex_of_terminalEdge :
    stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
  change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
    stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
      stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  fin_cases j
  decide

/-- Two edges with the same source and the same image have targets joined
by an edge whose image is constant, using the repeated-terminal 2-simplex. -/
theorem exists_edge_in_fiber_of_parallel_image_edges {X Y : SSet.{u}} (p : X ⟶ Y)
    [Fibration p] {f g : (Δ[1] : SSet.{u}) ⟶ X}
    (hStart : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g)
    (hImage : f ≫ p = g ≫ p) :
    ∃ h : (Δ[1] : SSet.{u}) ⟶ X,
      stdSimplex.δ (1 : Fin 2) ≫ h = stdSimplex.δ (0 : Fin 2) ≫ f ∧
      stdSimplex.δ (0 : Fin 2) ≫ h = stdSimplex.δ (0 : Fin 2) ≫ g ∧
      h ≫ p = stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) ≫ f ≫ p := by
  let a := horn₂₀.isPushout.desc f g hStart
  let b := degeneracyOne ≫ f ≫ p
  have ha₁ : horn₂₀.ι₀₁ ≫ a = f := horn₂₀.isPushout.inl_desc _ _ _
  have ha₂ : horn₂₀.ι₀₂ ≫ a = g := horn₂₀.isPushout.inr_desc _ _ _
  have sq : CommSq a (horn 2 0).ι p b := by
    constructor
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, ha₁, ← Category.assoc horn₂₀.ι₀₁]
      change f ≫ p = (horn.ι 0 2 (by decide) ≫ (horn 2 0).ι) ≫ b
      rw [horn.ι_ι]
      change f ≫ p = stdSimplex.δ (2 : Fin 3) ≫ degeneracyOne ≫ f ≫ p
      rw [← Category.assoc (stdSimplex.δ (2 : Fin 3)), δ₂_degeneracyOne, Category.id_comp]
    · rw [← Category.assoc, ha₂, ← Category.assoc horn₂₀.ι₀₂]
      change g ≫ p = (horn.ι 0 1 (by decide) ≫ (horn 2 0).ι) ≫ b
      rw [horn.ι_ι]
      change g ≫ p = stdSimplex.δ (1 : Fin 3) ≫ degeneracyOne ≫ f ≫ p
      rw [← Category.assoc (stdSimplex.δ (1 : Fin 3)), δ₁_degeneracyOne, Category.id_comp, hImage]
  let H := sq.lift
  have hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ H = f := by
    rw [← horn.ι_ι (0 : Fin 3) (2 : Fin 3) (by decide), Category.assoc]
    change horn₂₀.ι₀₁ ≫ (horn 2 0).ι ≫ sq.lift = _
    rw [sq.fac_left]
    exact ha₁
  have hδ₁ : stdSimplex.δ (1 : Fin 3) ≫ H = g := by
    rw [← horn.ι_ι (0 : Fin 3) (1 : Fin 3) (by decide), Category.assoc]
    change horn₂₀.ι₀₂ ≫ (horn 2 0).ι ≫ sq.lift = _
    rw [sq.fac_left]
    exact ha₂
  refine ⟨stdSimplex.δ (0 : Fin 3) ≫ H, ?_, ?_, ?_⟩
  · rw [← Category.assoc, first_vertex_of_terminalEdge, Category.assoc, hδ₂]
  · rw [← Category.assoc,
      show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from rfl,
      Category.assoc, hδ₁]
  · change stdSimplex.δ (0 : Fin 3) ≫ sq.lift ≫ p = _
    rw [sq.fac_right]
    change stdSimplex.δ (0 : Fin 3) ≫ degeneracyOne ≫ f ≫ p = _
    rw [← Category.assoc (stdSimplex.δ (0 : Fin 3)), δ₀_degeneracyOne, Category.assoc]
    rw [stdSimplex.isTerminalObj₀.hom_ext degeneracyZero (stdSimplex.isTerminalObj₀.from _)]

private theorem whiskerLeft_δ_source (A : SSet.{u}) :
    A ◁ stdSimplex.δ (1 : Fin 2) = fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem whiskerLeft_δ_target (A : SSet.{u}) :
    A ◁ stdSimplex.δ (0 : Fin 2) = fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem uncurry_point {A X : SSet.{u}} (f : A ⟶ X) :
    uncurry (functionSpaceDiagramPoint f) = fst A (Δ[0] : SSet.{u}) ≫ f := by
  have h := uncurry_functionSpaceDiagramPoint f (Δ[0] : SSet.{u})
  have hp : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [hp, Category.id_comp] using h

private theorem curry_fst {A X : SSet.{u}} (f : A ⟶ X) :
    curry (fst A (Δ[0] : SSet.{u}) ≫ f) = functionSpaceDiagramPoint f := by
  apply uncurry_injective
  rw [uncurry_curry, uncurry_point]

private theorem functionSpaceDiagramPoint_post {A X Y : SSet.{u}} (f : A ⟶ X) (p : X ⟶ Y) :
    functionSpaceDiagramPoint f ≫ (ihom A).map p = functionSpaceDiagramPoint (f ≫ p) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
    (functionSpaceVertexEquiv_post f p)

/-- Make a deformation from a strict section composite to the identity
constant over the base. The total space and base need not be Kan. -/
theorem exists_fiberwiseHomotopy_of_section_of_fibration {X Y : SSet.{u}} (p : X ⟶ Y)
    [Fibration p] (s : Y ⟶ X) (hs : s ≫ p = 𝟙 Y) (H : X ⊗ Δ[1] ⟶ X)
    (h₀ : SSet.ι₀ ≫ H = p ≫ s) (h₁ : SSet.ι₁ ≫ H = 𝟙 X) :
    ∃ K : X ⊗ Δ[1] ⟶ X,
      SSet.ι₀ ≫ K = p ≫ s ∧ SSet.ι₁ ≫ K = 𝟙 X ∧
        K ≫ p = fst X (Δ[1] : SSet.{u}) ≫ p := by
  let q := (ihom X).map p
  let g := curry H
  let f := g ≫ q ≫ (ihom X).map s
  have hg₀ : stdSimplex.δ (1 : Fin 2) ≫ g = functionSpaceDiagramPoint (p ≫ s) := by
    change stdSimplex.δ (1 : Fin 2) ≫ curry H = _
    rw [← curry_natural_left, whiskerLeft_δ_source, Category.assoc, h₀, curry_fst]
  have hg₁ : stdSimplex.δ (0 : Fin 2) ≫ g = functionSpaceDiagramPoint (𝟙 X) := by
    change stdSimplex.δ (0 : Fin 2) ≫ curry H = _
    rw [← curry_natural_left, whiskerLeft_δ_target, Category.assoc, h₁, curry_fst]
  have hImage : f ≫ q = g ≫ q := by
    simp only [f, q, Category.assoc, ← Functor.map_comp, hs, Category.comp_id]
  have hStart : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g := by
    change stdSimplex.δ (1 : Fin 2) ≫ g ≫ (ihom X).map p ≫ (ihom X).map s = _
    rw [← Category.assoc (stdSimplex.δ (1 : Fin 2)), hg₀, ← Category.assoc,
      functionSpaceDiagramPoint_post, functionSpaceDiagramPoint_post]
    rw [Category.assoc p s p, hs, Category.comp_id]
  have hf₁ : stdSimplex.δ (0 : Fin 2) ≫ f = functionSpaceDiagramPoint (p ≫ s) := by
    change stdSimplex.δ (0 : Fin 2) ≫ g ≫ (ihom X).map p ≫ (ihom X).map s = _
    rw [← Category.assoc (stdSimplex.δ (0 : Fin 2)), hg₁, ← Category.assoc,
      functionSpaceDiagramPoint_post, functionSpaceDiagramPoint_post, Category.id_comp]
  obtain ⟨k, hk₀, hk₁, hk⟩ := exists_edge_in_fiber_of_parallel_image_edges q hStart hImage
  have hk₀' := hk₀.trans hf₁
  have hk₁' := hk₁.trans hg₁
  let ins : X ⟶ X ⊗ (Δ[0] : SSet.{u}) :=
    lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  refine ⟨uncurry k, ?_, ?_, ?_⟩
  · obtain h := congrArg (· |> uncurry) hk₀'
    rw [uncurry_natural_left, whiskerLeft_δ_source, Category.assoc, uncurry_point] at h
    have hin := congrArg (ins ≫ ·) h
    simpa only [Category.assoc, ← Category.assoc ins, ins,
      CartesianMonoidalCategory.lift_fst, Category.id_comp] using hin
  · obtain h := congrArg (· |> uncurry) hk₁'
    rw [uncurry_natural_left, whiskerLeft_δ_target, Category.assoc, uncurry_point] at h
    have hin := congrArg (ins ≫ ·) h
    simpa only [Category.assoc, ← Category.assoc ins, ins,
      CartesianMonoidalCategory.lift_fst, Category.id_comp] using hin
  · have hpDiag : stdSimplex.δ (0 : Fin 2) ≫ f ≫ q = functionSpaceDiagramPoint p := by
      rw [← Category.assoc, hf₁]
      change functionSpaceDiagramPoint (p ≫ s) ≫ (ihom X).map p = _
      rw [functionSpaceDiagramPoint_post, Category.assoc, hs, Category.comp_id]
    have hk' : k ≫ (ihom X).map p = stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint p := by
      rw [← hpDiag]
      exact hk
    change uncurry k ≫ p = _
    rw [← uncurry_natural_right, hk']
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)), uncurry_functionSpaceDiagramPoint]

/-- A strict section and a simplicial deformation over the base solve every
monomorphism lifting square against the Kan fibration. -/
private theorem rlp_monomorphisms_of_fibration_of_fiberwiseHomotopy {X Y : SSet.{u}} (p : X ⟶ Y)
    [Fibration p] (s : Y ⟶ X) (hs : s ≫ p = 𝟙 Y) (H : X ⊗ Δ[1] ⟶ X)
    (h₀ : SSet.ι₀ ≫ H = p ≫ s) (h₁ : SSet.ι₁ ≫ H = 𝟙 X)
    (hbase : H ≫ p = fst X (Δ[1] : SSet.{u}) ≫ p) :
    (monomorphisms SSet.{u}).rlp p := by
  intro A B i hi
  let : Mono i := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let j := stdSimplex.δ.{u} (1 : Fin 2)
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  let lower := fst B (Δ[0] : SSet.{u}) ≫ b ≫ s
  let side := a ▷ (Δ[1] : SSet.{u}) ≫ H
  have compat : i ▷ (Δ[0] : SSet.{u}) ≫ lower = A ◁ j ≫ side := by
    change i ▷ (Δ[0] : SSet.{u}) ≫ fst B Δ[0] ≫ b ≫ s =
      A ◁ stdSimplex.δ (1 : Fin 2) ≫ a ▷ Δ[1] ≫ H
    rw [← Category.assoc (i ▷ Δ[0]), CartesianMonoidalCategory.whiskerRight_fst,
      whiskerLeft_δ_source]
    simp only [Category.assoc, SSet.ι₀_comp_assoc, h₀, sq.w_assoc]
  let a' := pp.isPushout.desc lower side compat
  let b' := fst B (Δ[1] : SSet.{u}) ≫ b
  let prism : CommSq a' pp.ι p b' := ⟨by
    apply pp.isPushout.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      change (fst B (Δ[0] : SSet.{u}) ≫ b ≫ s) ≫ p =
        B ◁ j ≫ fst B (Δ[1] : SSet.{u}) ≫ b
      rw [Category.assoc, Category.assoc, hs, Category.comp_id, ← Category.assoc (B ◁ j),
        CartesianMonoidalCategory.whiskerLeft_fst]
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι]
      change (a ▷ (Δ[1] : SSet.{u}) ≫ H) ≫ p = i ▷ Δ[1] ≫ fst B Δ[1] ≫ b
      rw [Category.assoc, hbase, ← Category.assoc (a ▷ Δ[1]),
        ← Category.assoc (i ▷ Δ[1]), CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, Category.assoc, sq.w]⟩
  have hLift := (anodyneExtensions_pushoutObjObjι pp anodyneExtensions_initialVertexStdSimplexOne) _
    ((HomotopicalAlgebra.fibration_iff _).1 (inferInstance : Fibration p))
  obtain ⟨fill⟩ := (hLift.sq_hasLift prism).exists_lift
  refine CommSq.HasLift.mk' ⟨SSet.ι₁ ≫ fill.l, ?_, ?_⟩
  · have hRight : pp.inr ≫ pp.ι = i ▷ (Δ[1] : SSet.{u}) := pp.inr_ι
    have hDesc : pp.inr ≫ a' = side := pp.isPushout.inr_desc _ _ _
    rw [← Category.assoc i, ← SSet.ι₁_comp, ← hRight, Category.assoc, Category.assoc, fill.fac_left,
      hDesc]
    change SSet.ι₁ ≫ a ▷ Δ[1] ≫ H = a
    rw [SSet.ι₁_comp_assoc, h₁, Category.comp_id]
  · rw [Category.assoc, fill.fac_right]
    change SSet.ι₁ ≫ fst B (Δ[1] : SSet.{u}) ≫ b = b
    rw [SSet.ι₁_fst_assoc]

private theorem anodyneExtensions_initialCylinder (A : SSet.{u}) :
    anodyneExtensions (SSet.ι₀ (X := A)) := by
  let e : A ≅ A ⊗ (Δ[0] : SSet.{u}) :=
    { hom := lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      inv := fst _ _
      hom_inv_id := CartesianMonoidalCategory.lift_fst _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have h : e.hom ≫ A ◁ stdSimplex.δ (1 : Fin 2) = SSet.ι₀ := by
    rw [whiskerLeft_δ_source, ← Category.assoc]
    change (e.hom ≫ e.inv) ≫ SSet.ι₀ = _
    rw [e.hom_inv_id, Category.id_comp]
  let : IsIso e.hom := e.isIso_hom
  have hE : (fibrations SSet.{u}).llp e.hom := llp_of_isIso _ _
  rw [← h]
  change (fibrations SSet.{u}).llp _
  exact (fibrations SSet.{u}).llp.comp_mem _ _ hE
    (anodyneExtensions_initialVertexStdSimplexOne.whiskerLeft A)

/-- A Kan fibration with Kan domain and a simplicial homotopy inverse lifts
against every simplicial monomorphism. -/
theorem rlp_monomorphisms_of_fibration_of_homotopyInverse {X Y : SSet.{u}} [X.KanComplex]
    (p : X ⟶ Y) [Fibration p] (u : Y ⟶ X)
    (H : SSet.Homotopy (p ≫ u) (𝟙 X)) (K : SSet.Homotopy (u ≫ p) (𝟙 Y)) :
    (monomorphisms SSet.{u}).rlp p := by
  let sq : CommSq u SSet.ι₀ p K.h := ⟨K.h₀.symm⟩
  have hLift := anodyneExtensions_initialCylinder Y p
    ((HomotopicalAlgebra.fibration_iff _).1 (inferInstance : Fibration p))
  obtain ⟨fill⟩ := (hLift.sq_hasLift sq).exists_lift
  let s := SSet.ι₁ ≫ fill.l
  have hs : s ≫ p = 𝟙 Y := by
    change (SSet.ι₁ ≫ fill.l) ≫ p = 𝟙 Y
    rw [Category.assoc, fill.fac_right, K.h₁]
  let f := curry (p ▷ (Δ[1] : SSet.{u}) ≫ fill.l)
  let g := curry H.h
  have hf₀ : stdSimplex.δ (1 : Fin 2) ≫ f = functionSpaceDiagramPoint (p ≫ u) := by
    change stdSimplex.δ (1 : Fin 2) ≫ curry (p ▷ (Δ[1] : SSet.{u}) ≫ fill.l) = _
    rw [← curry_natural_left, whiskerLeft_δ_source, Category.assoc, SSet.ι₀_comp_assoc,
      fill.fac_left, curry_fst]
  have hf₁ : stdSimplex.δ (0 : Fin 2) ≫ f = functionSpaceDiagramPoint (p ≫ s) := by
    change stdSimplex.δ (0 : Fin 2) ≫ curry (p ▷ (Δ[1] : SSet.{u}) ≫ fill.l) = _
    rw [← curry_natural_left, whiskerLeft_δ_target, Category.assoc, SSet.ι₁_comp_assoc]
    change curry (fst X (Δ[0] : SSet.{u}) ≫ p ≫ s) = _
    rw [curry_fst]
  have hg₀ : stdSimplex.δ (1 : Fin 2) ≫ g = functionSpaceDiagramPoint (p ≫ u) := by
    change stdSimplex.δ (1 : Fin 2) ≫ curry H.h = _
    rw [← curry_natural_left, whiskerLeft_δ_source, Category.assoc, H.h₀, curry_fst]
  have hg₁ : stdSimplex.δ (0 : Fin 2) ≫ g = functionSpaceDiagramPoint (𝟙 X) := by
    change stdSimplex.δ (0 : Fin 2) ≫ curry H.h = _
    rw [← curry_natural_left, whiskerLeft_δ_target, Category.assoc, H.h₁, curry_fst]
  obtain ⟨edge, hEdge₀, hEdge₁, _⟩ := exists_edge_in_fiber_of_parallel_image_edges
    (terminal.from ((ihom X).obj X)) (hf₀.trans hg₀.symm) (terminalIsTerminal.hom_ext _ _)
  let ins : X ⟶ X ⊗ (Δ[0] : SSet.{u}) :=
    lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  have he₀ : SSet.ι₀ ≫ uncurry edge = p ≫ s := by
    have h := congrArg (· |> uncurry) (hEdge₀.trans hf₁)
    rw [uncurry_natural_left, whiskerLeft_δ_source, Category.assoc, uncurry_point] at h
    have hin := congrArg (ins ≫ ·) h
    simpa only [Category.assoc, ← Category.assoc ins, ins,
      CartesianMonoidalCategory.lift_fst, Category.id_comp] using hin
  have he₁ : SSet.ι₁ ≫ uncurry edge = 𝟙 X := by
    have h := congrArg (· |> uncurry) (hEdge₁.trans hg₁)
    rw [uncurry_natural_left, whiskerLeft_δ_target, Category.assoc, uncurry_point] at h
    have hin := congrArg (ins ≫ ·) h
    simpa only [Category.assoc, ← Category.assoc ins, ins,
      CartesianMonoidalCategory.lift_fst, Category.id_comp] using hin
  obtain ⟨L, hl₀, hl₁, hlBase⟩ := exists_fiberwiseHomotopy_of_section_of_fibration p s hs
    (uncurry edge) he₀ he₁
  exact rlp_monomorphisms_of_fibration_of_fiberwiseHomotopy p s hs L hl₀ hl₁ hlBase

end LeanFormalizations.Quasicategories
