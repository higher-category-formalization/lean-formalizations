module

public import LeanFormalizations.Quasicategories.CocartesianFibrations
public import LeanFormalizations.Quasicategories.EdgeTransport
public import LeanFormalizations.Quasicategories.FirstOuterHornPrism

import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Source evaluation on cocartesian sections of an edge

A section whose edge is cocartesian belongs to the full simplicial subcomplex
of the strict section space. Source evaluation takes values in the unchanged
strict fiber of the ambient cocartesian fibration. This is the source-evaluation
input from the proof of [HTT Lemma 5.4.7.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=471).

The full-subcomplex construction follows the vertex predicate in `FinalVertices.lean`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- The map from the walking edge associated to a vertex of the section space. -/
noncomputable def sectionEdge {X Y : SSet.{u}} (p : X ⟶ Y) (g : Δ[1] ⟶ Y)
    (s : (sectionSpace p g) _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ X :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
    (sectionSpaceHomEquiv p g Δ[0] (SSet.yonedaEquiv.symm s)).val

/-- The full subcomplex on the sections whose edges are cocartesian. -/
@[expose]
noncomputable def cocartesianEdgeSections {X Y : SSet.{u}} (p : X ⟶ Y) (g : Δ[1] ⟶ Y) :
    (sectionSpace p g).Subcomplex where
  obj d := { s | ∀ v : ⦋0⦌ ⟶ d.unop,
    IsCocartesianEdge p (sectionEdge p g ((sectionSpace p g).map v.op s)) }
  map {d e} f := by
    intro x hx v
    simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using hx (v ≫ f.unop)

/-- Membership for a vertex is the cocartesian condition on its section edge. -/
@[simp]
theorem mem_cocartesianEdgeSections_obj_zero {X Y : SSet.{u}} (p : X ⟶ Y) (g : Δ[1] ⟶ Y)
    (s : (sectionSpace p g) _⦋0⦌) :
    s ∈ (cocartesianEdgeSections p g).obj (op ⦋0⦌) ↔ IsCocartesianEdge p (sectionEdge p g s) := by
  constructor
  · intro hs
    simpa only [op_id, Functor.map_id_apply] using hs (𝟙 ⦋0⦌)
  · intro hs v
    have hv : v = 𝟙 ⦋0⦌ := SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)
    simpa only [hv, op_id, Functor.map_id_apply] using hs

/-- Source evaluation on cocartesian sections, with the original strict fiber as codomain. -/
noncomputable def cocartesianEdgeSectionSource {X Y : SSet.{u}} (p : X ⟶ Y) (g : Δ[1] ⟶ Y) :
    (cocartesianEdgeSections p g : SSet.{u}) ⟶ pullback p (stdSimplex.δ (1 : Fin 2) ≫ g) :=
  (cocartesianEdgeSections p g).ι ≫ edgeSectionEvaluation p g 1

/-- Evaluating a family at a parameter vertex recovers its section edge. -/
theorem sectionEdge_vertex {X Y K : SSet.{u}} (p : X ⟶ Y) (g : Δ[1] ⟶ Y)
    (s : K ⟶ sectionSpace p g) (v : K _⦋0⦌) :
    sectionEdge p g (s.app (op ⦋0⦌) v) =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const v) ≫ (sectionSpaceHomEquiv p g K s).val := by
  rw [sectionEdge, ← SSet.yonedaEquiv_symm_comp, sectionSpaceHomEquiv_comp_parameter,
    ← Category.assoc]
  congr 1

private theorem sectionFamily_source {X Y K : SSet.{u}} (p : X ⟶ Y) (g : Δ[1] ⟶ Y)
    (s : K ⟶ sectionSpace p g) :
    stdSimplex.δ (1 : Fin 2) ▷ K ≫ (sectionSpaceHomEquiv p g K s).val =
      snd (Δ[0] : SSet.{u}) K ≫ s ≫ edgeSectionEvaluation p g 1 ≫ pullback.fst _ _ := by
  let j : K ⟶ (Δ[0] : SSet.{u}) ⊗ K :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
  have hj : j ≫ snd (Δ[0] : SSet.{u}) K = 𝟙 K := CartesianMonoidalCategory.lift_snd _ _
  have hInv : snd (Δ[0] : SSet.{u}) K ≫ j = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, hj, Category.comp_id, Category.id_comp]
  let : IsIso j := ⟨snd _ _, hj, hInv⟩
  apply (cancel_epi j).1
  rw [← Category.assoc j (snd _ _), hj, Category.id_comp]
  exact (edgeSectionEvaluation_fst_eq_family p g 1 s).symm

private def boundaryZeroVertex (n : ℕ) : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    trivial⟩

private theorem prismCorner_fromBoundary (n : ℕ) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (boundaryZeroVertex n)) ≫
      Subcomplex.unionProd.ι₁ (horn 1 0) (boundary (n + 1)) =
    SSet.yonedaEquiv.symm (firstOuterHornPrismCorner.{u} 0 n) := by
  let U := (horn.{u} 1 0).unionProd (boundary (n + 1))
  apply (cancel_mono U.ι).1
  apply SSet.yonedaEquiv.injective
  rw [Category.assoc, Subcomplex.unionProd.ι₁_ι, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change _ = (firstOuterHornPrismCorner.{u} 0 n).1
  rw [firstOuterHornPrismCorner_val]
  apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl

set_option maxHeartbeats 350000 in
private theorem exists_edgeSectionLift_boundary {X Y : SSet.{u}} (p : X ⟶ Y)
    [InnerFibration p] (g : Δ[1] ⟶ Y) (n : ℕ)
    {a : (∂Δ[n + 1] : SSet.{u}) ⟶ sectionSpace p g}
    {b : (Δ[n + 1] : SSet.{u}) ⟶ pullback p (stdSimplex.δ (1 : Fin 2) ≫ g)}
    (sq : CommSq a (boundary (n + 1)).ι (edgeSectionEvaluation p g 1) b)
    (hCorner : IsCocartesianEdge p (sectionEdge p g (a.app (op ⦋0⦌) (boundaryZeroVertex n)))) :
    sq.HasLift := by
  let H := horn.{u} 1 0
  let B := boundary.{u} (n + 1)
  let U := H.unionProd B
  let D := (Δ[n + 1] : SSet.{u})
  let δ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  let v := δ ≫ g
  let bX := b ≫ pullback.fst p v
  let F := (sectionSpaceHomEquiv p g (B : SSet.{u}) a).val
  let G := snd (H : SSet.{u}) D ≫ bX
  let po := Subcomplex.unionProd.isPushout H B
  have h₀ : initialVertexHornIso.{u}.hom ≫ H.ι = δ := initialVertexHornIso_hom_ι
  have h₁ : H.ι = initialVertexHornIso.{u}.inv ≫ δ := by
    apply (cancel_epi (initialVertexHornIso.{u}.hom)).1
    rw [h₀, Iso.hom_inv_id_assoc]
  have hF : H.ι ▷ (B : SSet.{u}) ≫ F =
      snd (H : SSet.{u}) (B : SSet.{u}) ≫ a ≫ edgeSectionEvaluation p g 1 ≫ pullback.fst p v := by
    apply (cancel_epi (initialVertexHornIso.{u}.hom ▷ (B : SSet.{u}))).1
    rw [← comp_whiskerRight_assoc, h₀, sectionFamily_source, whiskerRight_snd_assoc]
  have agree : H.ι ▷ (B : SSet.{u}) ≫ F = (H : SSet.{u}) ◁ B.ι ≫ G := by
    rw [hF, ← Category.assoc a, sq.w, Category.assoc]
    exact (whiskerLeft_snd_assoc _ _ _).symm
  let side := po.desc F G agree
  have hSource : snd (H : SSet.{u}) D ≫ b ≫ pullback.snd p v =
      fst (H : SSet.{u}) D ≫ initialVertexHornIso.{u}.inv :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hG : G ≫ p = H.ι ▷ D ≫ fst (Δ[1] : SSet.{u}) D ≫ g := by
    calc
      _ = (snd (H : SSet.{u}) D ≫ b ≫ pullback.snd p v) ≫ δ ≫ g := by
        simp only [G, bX, Category.assoc, pullback.condition, v]
      _ = fst (H : SSet.{u}) D ≫ initialVertexHornIso.{u}.inv ≫ δ ≫ g := by
        rw [hSource, Category.assoc]
      _ = _ := by
        rw [h₁, comp_whiskerRight_assoc, whiskerRight_fst_assoc, whiskerRight_fst_assoc]
  let square : CommSq side U.ι p (fst (Δ[1] : SSet.{u}) D ≫ g) := ⟨by
    apply po.hom_ext
    · rw [Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_fst_assoc]
      change (Subcomplex.unionProd.ι₁ H B ≫ side) ≫ p = _
      rw [po.inl_desc]
      exact (sectionSpaceHomEquiv p g (B : SSet.{u}) a).property
    · rw [Subcomplex.unionProd.ι₂_ι_assoc]
      change (Subcomplex.unionProd.ι₂ H B ≫ side) ≫ p = _
      rw [po.inr_desc]
      exact hG⟩
  have hEdge : SSet.yonedaEquiv.symm (side.app (op ⦋1⦌) (firstOuterHornPrismCorner 0 n)) =
      sectionEdge p g (a.app (op ⦋0⦌) (boundaryZeroVertex n)) := by
    rw [← SSet.yonedaEquiv_symm_comp, ← prismCorner_fromBoundary, Category.assoc, po.inl_desc,
      sectionEdge_vertex]
  obtain ⟨fill⟩ := (hasLift_firstOuterHornPrism_of_corner_lifts p 0 n square (by
    intro d s t cellSq he
    exact (isCocartesianEdge_iff_hasLift_firstOuterHorn p _).1 hCorner d cellSq
      (he.trans hEdge))).exists_lift
  have fleft : (Δ[1] : SSet.{u}) ◁ B.ι ≫ fill.l = F := by
    rw [← Subcomplex.unionProd.ι₁_ι_assoc, fill.fac_left]
    exact po.inl_desc _ _ _
  have fright : H.ι ▷ D ≫ fill.l = G := by
    rw [← Subcomplex.unionProd.ι₂_ι_assoc, fill.fac_left]
    exact po.inr_desc _ _ _
  let l := (sectionSpaceHomEquiv p g D).symm ⟨fill.l, fill.fac_right⟩
  have hl : (sectionSpaceHomEquiv p g D l).val = fill.l :=
    congrArg Subtype.val (Equiv.apply_symm_apply (sectionSpaceHomEquiv p g D) _)
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply (sectionSpaceHomEquiv p g (B : SSet.{u})).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, hl]
    exact fleft
  · apply pullback.hom_ext
    · change (l ≫ edgeSectionEvaluation p g 1) ≫ pullback.fst p v = bX
      rw [Category.assoc, edgeSectionEvaluation_fst_eq_family, hl]
      change lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 D) ≫ δ ▷ D ≫ fill.l = bX
      rw [← h₀, comp_whiskerRight_assoc, fright]
      have hProj : initialVertexHornIso.{u}.hom ▷ D ≫ snd (H : SSet.{u}) D ≫ bX =
          snd (Δ[0] : SSet.{u}) D ≫ bX := whiskerRight_snd_assoc _ _ _
      change lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 D) ≫
        initialVertexHornIso.{u}.hom ▷ D ≫ snd (H : SSet.{u}) D ≫ bX = bX
      rw [hProj, lift_snd_assoc, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem range_le_cocartesianEdgeSections {X Y K : SSet.{u}} (p : X ⟶ Y)
    (g : Δ[1] ⟶ Y) (l : K ⟶ sectionSpace p g)
    (hl : ∀ w : K _⦋0⦌, IsCocartesianEdge p (sectionEdge p g (l.app (op ⦋0⦌) w))) :
    Subcomplex.range l ≤ cocartesianEdgeSections p g := by
  rintro d _ ⟨z, rfl⟩ w
  have h := ConcreteCategory.congr_hom (l.naturality w.op) z
  exact h ▸ hl (K.map w.op z)

private theorem hasLift_cocartesianSource_boundaryZero {X Y : SSet.{u}}
    (p : X ⟶ Y) (hp : cocartesianFibrations p) (g : Δ[1] ⟶ Y)
    {a : (∂Δ[0] : SSet.{u}) ⟶ cocartesianEdgeSections p g}
    {b : (Δ[0] : SSet.{u}) ⟶ pullback p (stdSimplex.δ (1 : Fin 2) ≫ g)}
    (sq : CommSq a (boundary 0).ι (cocartesianEdgeSectionSource p g) b) : sq.HasLift := by
  let P := (Δ[0] : SSet.{u})
  let v := stdSimplex.δ (1 : Fin 2) ≫ g
  let bX := b ≫ pullback.fst p v
  have hb : b ≫ pullback.snd p v = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hOver : bX ≫ p = v := by
    dsimp only [bX]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hb, Category.id_comp]
  obtain ⟨e, hSource, he, heCocartesian⟩ := hp.2 bX g hOver
  let l := (sectionSpaceHomEquiv p g P).symm ⟨fst _ _ ≫ e, by rw [Category.assoc, he]⟩
  have hl : (sectionSpaceHomEquiv p g P l).val = fst _ _ ≫ e :=
    congrArg Subtype.val (Equiv.apply_symm_apply (sectionSpaceHomEquiv p g P) _)
  have hEval : l ≫ edgeSectionEvaluation p g 1 = b := by
    apply pullback.hom_ext
    · change (l ≫ edgeSectionEvaluation p g 1) ≫ pullback.fst p v = bX
      rw [Category.assoc, edgeSectionEvaluation_fst_eq_family, hl, whiskerRight_fst_assoc,
        lift_fst_assoc]
      rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 P),
        Category.id_comp]
      exact hSource
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hRange : Subcomplex.range l ≤ cocartesianEdgeSections p g := by
    apply range_le_cocartesianEdgeSections
    intro w
    rw [sectionEdge_vertex, hl, lift_fst_assoc, Category.id_comp]
    exact heCocartesian
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift l hRange, boundary.hom_ext₀, ?_⟩
  rw [cocartesianEdgeSectionSource, ← Category.assoc, Subcomplex.lift_ι]
  exact hEval

private theorem hasLift_cocartesianSource_positiveBoundary {X Y : SSet.{u}}
    (p : X ⟶ Y) [InnerFibration p] (g : Δ[1] ⟶ Y) (n : ℕ)
    {a : (∂Δ[n + 1] : SSet.{u}) ⟶ cocartesianEdgeSections p g}
    {b : (Δ[n + 1] : SSet.{u}) ⟶ pullback p (stdSimplex.δ (1 : Fin 2) ≫ g)}
    (sq : CommSq a (boundary (n + 1)).ι (cocartesianEdgeSectionSource p g) b) : sq.HasLift := by
  let C := cocartesianEdgeSections p g
  let i := (boundary (n + 1)).ι
  let a' := a ≫ C.ι
  have square : CommSq a' i (edgeSectionEvaluation p g 1) b :=
    ⟨(Category.assoc _ _ _).trans sq.w⟩
  have hMarked (w : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) :
      IsCocartesianEdge p (sectionEdge p g (a'.app (op ⦋0⦌) w)) :=
    (mem_cocartesianEdgeSections_obj_zero p g _).1 (a.app (op ⦋0⦌) w).property
  obtain ⟨l⟩ := (exists_edgeSectionLift_boundary p g n square (hMarked (boundaryZeroVertex n))).exists_lift
  have hRange : Subcomplex.range l.l ≤ C := by
    apply range_le_cocartesianEdgeSections
    intro w
    let z : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
      ⟨w, by rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; trivial⟩
    have h := ConcreteCategory.congr_hom (congr_app l.fac_left (op ⦋0⦌)) z
    change l.l.app (op ⦋0⦌) w = a'.app (op ⦋0⦌) z at h
    rw [h]
    exact hMarked z
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift l.l hRange, ?_, ?_⟩
  · apply (cancel_mono C.ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    exact l.fac_left
  · rw [cocartesianEdgeSectionSource, ← Category.assoc, Subcomplex.lift_ι]
    exact l.fac_right

/-- Source evaluation on cocartesian sections is a trivial fibration of simplicial
sets, with values in the strict fiber over the source of the prescribed edge. -/
theorem rlp_monomorphisms_cocartesianEdgeSectionSource {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : cocartesianFibrations p) (g : Δ[1] ⟶ Y) :
    (monomorphisms SSet.{u}).rlp (cocartesianEdgeSectionSource p g) := by
  let : InnerFibration p := (innerFibration_iff p).2 hp.1
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  cases n with
  | zero => exact ⟨hasLift_cocartesianSource_boundaryZero p hp g⟩
  | succ n => exact ⟨hasLift_cocartesianSource_positiveBoundary p g n⟩

end LeanFormalizations.Quasicategories
