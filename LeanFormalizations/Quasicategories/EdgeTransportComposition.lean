module

public import LeanFormalizations.Quasicategories.KanHomotopyCategory
public import LeanFormalizations.Quasicategories.TriangleEndpointEvaluation
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Identity and composition of edge transport

Transport takes values in the actual Kan pullbacks at the source and target
vertices of a simplicial edge. The class is independent of the section used
to choose lifts. Constant families give identity transport. Over a triangle,
the family for the first edge and the family for the second edge reindexed
by the first transport glue to a diagonal family with the composite
endpoint map.

[HTT triangle argument for transport](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L109-L132)
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.KanHomotopyCategory

open SSet

/-- The first vertex of a representable edge is its specified source. -/
theorem edgeMap_source {Y : SSet.{u}} {x y : Y _⦋0⦌} (e : Edge x y) :
    stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm x := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]

/-- The last vertex of a representable edge is its specified target. -/
theorem edgeMap_target {Y : SSet.{u}} {x y : Y _⦋0⦌} (e : Edge x y) :
    stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm y := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]

/-- Evaluate sections in the fiber at the source vertex named by the edge. -/
@[expose]
noncomputable def edgeSourceEvaluation {X Y : SSet.{u}} (p : X ⟶ Y)
    {x y : Y _⦋0⦌} (e : Edge x y) :
    sectionSpace p (SSet.yonedaEquiv.symm e.edge) ⟶ pullback p (SSet.yonedaEquiv.symm x) :=
  edgeSectionEvaluation p _ 1 ≫ eqToHom (congrArg (fun a : Δ[0] ⟶ Y ↦ pullback p a) (edgeMap_source e))

/-- Evaluate sections in the fiber at the target vertex named by the edge. -/
@[expose]
noncomputable def edgeTargetEvaluation {X Y : SSet.{u}} (p : X ⟶ Y)
    {x y : Y _⦋0⦌} (e : Edge x y) :
    sectionSpace p (SSet.yonedaEquiv.symm e.edge) ⟶ pullback p (SSet.yonedaEquiv.symm y) :=
  edgeSectionEvaluation p _ 0 ≫ eqToHom (congrArg (fun a : Δ[0] ⟶ Y ↦ pullback p a) (edgeMap_target e))

private theorem exists_sourceSection {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) {x y : Y _⦋0⦌} (e : Edge x y) :
    ∃ s : pullback p (SSet.yonedaEquiv.symm x) ⟶ sectionSpace p (SSet.yonedaEquiv.symm e.edge),
      s ≫ edgeSourceEvaluation p e = 𝟙 _ := by
  obtain ⟨s, hs⟩ := exists_section_edgeSectionEvaluation_source p hp
    (SSet.yonedaEquiv.symm e.edge)
  let h := congrArg (fun a : Δ[0] ⟶ Y ↦ pullback p a) (edgeMap_source e)
  refine ⟨eqToHom h.symm ≫ s, ?_⟩
  change (eqToHom h.symm ≫ s) ≫ edgeSectionEvaluation p (SSet.yonedaEquiv.symm e.edge) 1
      ≫ eqToHom h = _
  rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp, eqToHom_trans]
  rfl

/-- Transport between the fibers named by the source and target vertices of an edge. -/
noncomputable def transportOnEdge {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) {x y : Y _⦋0⦌} (e : Edge x y) :
    vertexFiber p hp (SSet.yonedaEquiv.symm x) ⟶ vertexFiber p hp (SSet.yonedaEquiv.symm y) :=
  classOf ((exists_sourceSection p hp e).choose ≫ edgeTargetEvaluation p e)

/-- Any section of source evaluation gives the same class of transport. -/
theorem transportOnEdge_eq_of_sourceSection {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) {x y : Y _⦋0⦌} (e : Edge x y)
    (s : pullback p (SSet.yonedaEquiv.symm x) ⟶ sectionSpace p (SSet.yonedaEquiv.symm e.edge))
    (hs : s ≫ edgeSourceEvaluation p e = 𝟙 _) :
    classOf (X := vertexFiber p hp (SSet.yonedaEquiv.symm x))
      (Y := vertexFiber p hp (SSet.yonedaEquiv.symm y)) (s ≫ edgeTargetEvaluation p e) =
      transportOnEdge p hp e := by
  let t := (exists_sourceSection p hp e).choose
  have ht := (exists_sourceSection p hp e).choose_spec
  let q := edgeSectionEvaluation p (SSet.yonedaEquiv.symm e.edge) 1
  let h := congrArg (fun a : Δ[0] ⟶ Y ↦ pullback p a) (edgeMap_source e)
  have hst : s ≫ q = t ≫ q := by
    let : IsIso (eqToHom h) := inferInstance
    apply (cancel_mono (eqToHom h)).1
    have he := hs.trans ht.symm
    change s ≫ q ≫ eqToHom h = t ≫ q ≫ eqToHom h at he
    simpa only [Category.assoc] using he
  obtain ⟨H, h₀, h₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms
    (rlp_monomorphisms_edgeSectionEvaluation_source p hp (SSet.yonedaEquiv.symm e.edge))
    hst rfl
  apply (classOf_eq_iff_homotopy _ _).2
  change Nonempty (SSet.Homotopy (s ≫ edgeTargetEvaluation p e) (t ≫ edgeTargetEvaluation p e))
  exact ⟨homotopyOfCoherentCylinder (H ≫ edgeTargetEvaluation p e)
    (by rw [← Category.assoc, h₀]) (by rw [← Category.assoc, h₁])⟩

private theorem pullback_fst_congr {X Y : SSet.{u}} (p : X ⟶ Y)
    (a b : (Δ[0] : SSet.{u}) ⟶ Y) (h : a = b) :
    eqToHom (congrArg (fun c : (Δ[0] : SSet.{u}) ⟶ Y ↦ pullback p c) h) ≫
      pullback.fst p b = pullback.fst p a := by
  subst b
  simp

/-- The constant family along a degenerate edge has both vertex evaluations
equal to the identity after identifying each endpoint with the base point. -/
private theorem exists_constantEdgeSection {X Y : SSet.{u}} (p : X ⟶ Y) (v : Y _⦋0⦌) :
    let g : (Δ[1] : SSet.{u}) ⟶ Y := SSet.const v
    let a : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const v
    ∃ s : pullback p a ⟶ sectionSpace p g,
      ∀ i : Fin 2,
        s ≫ edgeSectionEvaluation p g i ≫
          eqToHom (congrArg (fun c : (Δ[0] : SSet.{u}) ⟶ Y ↦ pullback p c)
            (show stdSimplex.δ i ≫ g = a from SSet.comp_const (stdSimplex.δ i) v)) = 𝟙 _ := by
  let g : (Δ[1] : SSet.{u}) ⟶ Y := SSet.const v
  let a : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const v
  let K := pullback p a
  let f : Δ[1] ⊗ K ⟶ X := snd _ _ ≫ pullback.fst p a
  have hf : f ≫ p = fst _ _ ≫ g := by
    rw [Category.assoc, pullback.condition]
    simp only [g, a, SSet.comp_const]
  let s := (sectionSpaceHomEquiv p g K).symm ⟨f, hf⟩
  refine ⟨s, ?_⟩
  intro i
  apply pullback.hom_ext
  · have he :
        eqToHom (congrArg (fun c : (Δ[0] : SSet.{u}) ⟶ Y ↦ pullback p c)
            (show stdSimplex.δ i ≫ g = a from SSet.comp_const (stdSimplex.δ i) v)) ≫
          pullback.fst p a = pullback.fst p (stdSimplex.δ i ≫ g) :=
      pullback_fst_congr p _ _ (SSet.comp_const (stdSimplex.δ i) v)
    rw [Category.assoc, Category.assoc, he, Category.id_comp,
      edgeSectionEvaluation_fst_eq_family, Equiv.apply_symm_apply]
    change lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
      stdSimplex.δ i ▷ K ≫ snd Δ[1] K ≫ pullback.fst p a = pullback.fst p a
    rw [CartesianMonoidalCategory.whiskerRight_snd_assoc,
      CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem identity_edgeMap {Y : SSet.{u}} (x : Y _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id x).edge = (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Y) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, Edge.id_edge]
  change Y.map (SimplexCategory.σ (0 : Fin 1)).op x =
    Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
  have h : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    exact (show Subsingleton (Fin 1) from inferInstance).elim _ _
  rw [h]

private theorem exists_section_id {X Y : SSet.{u}} (p : X ⟶ Y) (x : Y _⦋0⦌) :
    ∃ s : pullback p (SSet.yonedaEquiv.symm x) ⟶ sectionSpace p (SSet.yonedaEquiv.symm (Edge.id x).edge),
      s ≫ edgeSourceEvaluation p (Edge.id x) = 𝟙 _ ∧ s ≫ edgeTargetEvaluation p (Edge.id x) = 𝟙 _ := by
  have hh (g : (Δ[1] : SSet.{u}) ⟶ Y) (a : (Δ[0] : SSet.{u}) ⟶ Y)
      (hg : g = SSet.const x) (ha : a = SSet.const x)
      (h : ∀ i : Fin 2, stdSimplex.δ i ≫ g = a) :
      ∃ s : pullback p a ⟶ sectionSpace p g,
        ∀ i : Fin 2, s ≫ edgeSectionEvaluation p g i ≫
          eqToHom (congrArg (fun c : Δ[0] ⟶ Y ↦ pullback p c) (h i)) = 𝟙 _ := by
    subst g
    subst a
    exact exists_constantEdgeSection p x
  have h : ∀ i : Fin 2, stdSimplex.δ i ≫ SSet.yonedaEquiv.symm (Edge.id x).edge =
      SSet.yonedaEquiv.symm x := by
    intro i
    fin_cases i
    · exact edgeMap_target (Edge.id x)
    · exact edgeMap_source (Edge.id x)
  obtain ⟨s, hs⟩ := hh _ _ (identity_edgeMap x) (SSet.yonedaEquiv_symm_zero x) h
  exact ⟨s, hs 1, hs 0⟩

/-- Transport along a degenerate edge is the identity of its vertex fiber. -/
theorem transportOnEdge_id {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) (x : Y _⦋0⦌) :
    transportOnEdge p hp (Edge.id x) = 𝟙 (vertexFiber p hp (SSet.yonedaEquiv.symm x)) := by
  obtain ⟨s, hs, ht⟩ := exists_section_id p x
  rw [← transportOnEdge_eq_of_sourceSection p hp (Edge.id x) s hs]
  exact (congrArg (classOf (X := vertexFiber p hp (SSet.yonedaEquiv.symm x))
    (Y := vertexFiber p hp (SSet.yonedaEquiv.symm x))) ht).trans (classOf_id _)

/-- Projecting the identified source fiber gives the source map into the total space. -/
theorem edgeSourceEvaluation_fst {X Y : SSet.{u}} (p : X ⟶ Y)
    {x y : Y _⦋0⦌} (e : Edge x y) :
    edgeSourceEvaluation p e ≫ pullback.fst p (SSet.yonedaEquiv.symm x) =
      edgeSectionEvaluationToTotal p (SSet.yonedaEquiv.symm e.edge) 1 := by
  unfold edgeSourceEvaluation edgeSectionEvaluationToTotal
  rw [Category.assoc, pullback_fst_congr p _ _ (edgeMap_source e)]

/-- Projecting the identified target fiber gives the target map into the total space. -/
theorem edgeTargetEvaluation_fst {X Y : SSet.{u}} (p : X ⟶ Y)
    {x y : Y _⦋0⦌} (e : Edge x y) :
    edgeTargetEvaluation p e ≫ pullback.fst p (SSet.yonedaEquiv.symm y) =
      edgeSectionEvaluationToTotal p (SSet.yonedaEquiv.symm e.edge) 0 := by
  unfold edgeTargetEvaluation edgeSectionEvaluationToTotal
  rw [Category.assoc, pullback_fst_congr p _ _ (edgeMap_target e)]

private theorem exists_diagonalSection_of_compStruct {X Y K : SSet.{u}}
    (p : X ⟶ Y) (hp : leftFibrations p)
    {x₀ x₁ x₂ : Y _⦋0⦌}
    {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₀₂ : Edge x₀ x₂}
    (t : Edge.CompStruct e₀₁ e₁₂ e₀₂)
    (a : K ⟶ sectionSpace p (SSet.yonedaEquiv.symm e₀₁.edge))
    (b : K ⟶ sectionSpace p (SSet.yonedaEquiv.symm e₁₂.edge))
    (hab : a ≫ edgeTargetEvaluation p e₀₁ = b ≫ edgeSourceEvaluation p e₁₂) :
    ∃ c : K ⟶ sectionSpace p (SSet.yonedaEquiv.symm e₀₂.edge),
      c ≫ edgeSourceEvaluation p e₀₂ = a ≫ edgeSourceEvaluation p e₀₁ ∧
      c ≫ edgeTargetEvaluation p e₀₂ = b ≫ edgeTargetEvaluation p e₁₂ := by
  let g : (Δ[2] : SSet.{u}) ⟶ Y := SSet.yonedaEquiv.symm t.simplex
  have h₂ : stdSimplex.δ (2 : Fin 3) ≫ g = SSet.yonedaEquiv.symm e₀₁.edge := by
    change stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]
  have h₀ : stdSimplex.δ (0 : Fin 3) ≫ g = SSet.yonedaEquiv.symm e₁₂.edge := by
    change stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]
  have h₁ : stdSimplex.δ (1 : Fin 3) ≫ g = SSet.yonedaEquiv.symm e₀₂.edge := by
    change stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁]
  have hh (g₀₁ g₁₂ g₀₂ : (Δ[1] : SSet.{u}) ⟶ Y)
      (h₀₁ : stdSimplex.δ (2 : Fin 3) ≫ g = g₀₁)
      (h₁₂ : stdSimplex.δ (0 : Fin 3) ≫ g = g₁₂)
      (h₀₂ : stdSimplex.δ (1 : Fin 3) ≫ g = g₀₂) :
      ∀ (a : K ⟶ sectionSpace p g₀₁) (b : K ⟶ sectionSpace p g₁₂),
        a ≫ edgeSectionEvaluationToTotal p g₀₁ 0 = b ≫ edgeSectionEvaluationToTotal p g₁₂ 1 →
        ∃ c : K ⟶ sectionSpace p g₀₂, c ≫ edgeSectionEvaluationToTotal p g₀₂ 1 =
          a ≫ edgeSectionEvaluationToTotal p g₀₁ 1 ∧ c ≫ edgeSectionEvaluationToTotal p g₀₂ 0 =
          b ≫ edgeSectionEvaluationToTotal p g₁₂ 0 := by
    subst g₀₁
    subst g₁₂
    subst g₀₂
    exact exists_diagonalEdgeSection_of_leftFibrations p hp g
  have hm : a ≫ edgeSectionEvaluationToTotal p (SSet.yonedaEquiv.symm e₀₁.edge) 0 =
      b ≫ edgeSectionEvaluationToTotal p (SSet.yonedaEquiv.symm e₁₂.edge) 1 := by
    rw [← edgeTargetEvaluation_fst, ← edgeSourceEvaluation_fst, ← Category.assoc, ← Category.assoc, hab]
  obtain ⟨c, hc₀, hc₁⟩ := hh _ _ _ h₂ h₀ h₁ a b hm
  refine ⟨c, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, edgeSourceEvaluation_fst, edgeSourceEvaluation_fst]
      exact hc₀
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, edgeTargetEvaluation_fst, edgeTargetEvaluation_fst]
      exact hc₁
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Transport respects the composition represented by an actual two-simplex
of the base. -/
theorem transportOnEdge_comp {X Y : SSet.{u}} (p : X ⟶ Y) (hp : leftFibrations p)
    {x₀ x₁ x₂ : Y _⦋0⦌}
    {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₀₂ : Edge x₀ x₂}
    (t : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    transportOnEdge p hp e₀₁ ≫ transportOnEdge p hp e₁₂ =
      transportOnEdge p hp e₀₂ := by
  obtain ⟨s₀₁, hs₀₁⟩ := exists_sourceSection p hp e₀₁
  obtain ⟨s₁₂, hs₁₂⟩ := exists_sourceSection p hp e₁₂
  let b := (s₀₁ ≫ edgeTargetEvaluation p e₀₁) ≫ s₁₂
  have h : s₀₁ ≫ edgeTargetEvaluation p e₀₁ = b ≫ edgeSourceEvaluation p e₁₂ := by
    change _ = (_ ≫ s₁₂) ≫ edgeSourceEvaluation p e₁₂
    rw [Category.assoc, hs₁₂, Category.comp_id]
  obtain ⟨c, hc₀, hc₁⟩ := exists_diagonalSection_of_compStruct p hp t s₀₁ b h
  rw [← transportOnEdge_eq_of_sourceSection p hp e₀₁ s₀₁ hs₀₁,
    ← transportOnEdge_eq_of_sourceSection p hp e₁₂ s₁₂ hs₁₂,
    ← transportOnEdge_eq_of_sourceSection p hp e₀₂ c (hc₀.trans hs₀₁), ← classOf_comp]
  apply congrArg (classOf (X := vertexFiber p hp (SSet.yonedaEquiv.symm x₀))
    (Y := vertexFiber p hp (SSet.yonedaEquiv.symm x₂)))
  exact (Category.assoc _ _ _).symm.trans hc₁.symm
end LeanFormalizations.Quasicategories.KanHomotopyCategory
