module

public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
public import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.HornBoundaryPushout
import Mathlib.Tactic.FinCases

/-!
# Inverses for the components of a vertical unit

[Riehl–Verity, *Elements*, Exercise F.3.i, p.556](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=570).

In the last paragraph of the proof of F.3.1, the component at a is an
endomorphism of ua in B. Its projection to A is already degenerate.
Only dimension two of (F.3.2) is needed. Attach that endomorphism as
face 2 or face 0 of a boundary with two constant sides. Lifting over
the constant triangle gives the two inverse identities with the same
degenerate inverse. Hence D.4.19 applies to the given cylinder restricted
along the section. We do not assume an adjunction, or construct the
section or the cylinder here.

Mathlib, Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`):
* [Boundary](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.lean#L170-L205) by Johan Commelin, Kim Morrison
  and Adam Topaz (copyright 2021 Kim Morrison).
* [Horns](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Horn.lean#L329) and [Yoneda](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L307-L345)
  by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright 2021 Kim Morrison).
* [Inverse data](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L212-L310) by Joël Riou and Arnoud van der Leer
  (copyright 2025 Joël Riou).
* [Homotopy category](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L569-L582) by Mario Carneiro,
  Emily Riehl and Joël Riou (copyright 2024 Mario Carneiro and Emily Riehl).
* [Cylinder endpoints](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L175-L207) by Joël Riou and Jack McKoen
  (copyright 2024 Joël Riou).
* [Pushout descent](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L243-L265)
  by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison).
* [Cartesian products](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L315-L321)
  by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier (copyright 2019 Kim Morrison and Adam Topaz).
* [Currying](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L161-L194)
  by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou (copyright 2020 Kim Morrison).
-/

public section
open CategoryTheory Limits SSet CartesianMonoidalCategory MonoidalCategory MonoidalClosed
open scoped Simplicial
universe u
namespace LeanFormalizations.Quasicategories.VerticalUnit
open PointwiseIsomorphisms SSet.HomotopyCategory

variable {A B : SSet.{u}} (p : B ⟶ A) {x : B _⦋0⦌} (e : B.Edge x x)

private theorem edge_id :
    SSet.yonedaEquiv.symm (Edge.id x).edge = (SSet.const x : Δ[1] ⟶ B) := by
  rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]

variable (h : ∀ (d : (∂Δ[2] : SSet) ⟶ B) (b : Δ[2] ⟶ A),
    d ≫ p = (boundary 2).ι ≫ b → d.app _ (boundaryLastVertex 1) = x →
    ∃ l : Δ[2] ⟶ B, (boundary 2).ι ≫ l = d ∧ l ≫ p = b)
  (v : SSet.yonedaEquiv.symm e.edge ≫ p = SSet.const (p.app _ x))

section
include h v

private theorem triangle (i : Fin 3) :
    ∃ s : B _⦋2⦌, B.δ i s = e.edge ∧
      ∀ j : Fin 3, j ≠ i → B.δ j s = (Edge.id x).edge := by
  let f := SSet.yonedaEquiv.symm e.edge
  have hf : missingFaceBoundary i ≫ SSet.const x = (boundary 1).ι ≫ f := by
    apply boundary.hom_ext
    intro j
    rw [SSet.comp_const, SSet.comp_const, ← Category.assoc, boundary.ι_ι]
    unfold f
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    fin_cases j
    · exact congrArg (fun y ↦ (SSet.const y : Δ[0] ⟶ B)) e.tgt_eq.symm
    · exact congrArg (fun y ↦ (SSet.const y : Δ[0] ⟶ B)) e.src_eq.symm
  let sq := hornBoundary_isPushout.{u} i
  let d := sq.desc _ _ hf
  have hd : hornBoundaryInclusion i ≫ d = SSet.const x := sq.inl_desc _ _ _
  have he : boundary.ι i ≫ d = f := sq.inr_desc _ _ _
  have hj (j : Fin 3) (hj : j ≠ i) : boundary.ι j ≫ d = SSet.const x := by
    have a : boundary.ι j = horn.ι i j hj ≫ hornBoundaryInclusion i := by
      apply (cancel_mono (boundary 2).ι).mp
      rw [boundary.ι_ι, Category.assoc, hornBoundaryInclusion_comp, horn.ι_ι]
    rw [a, Category.assoc, hd, SSet.comp_const]
  have hx : d.app _ (boundaryLastVertex 1) = x := by
    have a : (boundary.ι.{u} 0).app _ (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
        boundaryLastVertex 1 := by
      apply Subtype.ext
      rfl
    rw [← a]
    change (boundary.ι (0 : Fin 3) ≫ d).app _ _ = _
    by_cases hi : i = 0
    · subst i
      rw [he]
      have eq := congrArg SSet.yonedaEquiv
        (stdSimplex.δ_comp_yonedaEquiv_symm e.edge (0 : Fin 2))
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply, Edge.tgt_eq] at eq
      exact eq
    · rw [hj 0 (Ne.symm hi)]
      have eq := SSet.yonedaEquiv_comp
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : Δ[0] ⟶ Δ[1]) (SSet.const x)
      rw [SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at eq
      exact eq.symm
  have hp : d ≫ p = (boundary 2).ι ≫ SSet.const (p.app _ x) := by
    apply sq.hom_ext
    · rw [← Category.assoc, hd, SSet.const_comp, SSet.comp_const, SSet.comp_const]
    · rw [← Category.assoc, he, SSet.comp_const, SSet.comp_const]
      exact v
  obtain ⟨l, hl, _⟩ := h _ _ hp hx
  refine ⟨SSet.yonedaEquiv l, ?_, fun j hj' ↦ ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, hl, he]
    exact Equiv.apply_symm_apply _ _
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, hl, hj j hj',
      ← edge_id, Equiv.apply_symm_apply]

/-- The degenerate edge is an inverse, witnessed by both triangles. -/
theorem inverse :
    (∃ r : e.InvStruct, r.inv = Edge.id x) ∧ homMk e = 𝟙 _ := by
  obtain ⟨s, hs, ks⟩ := triangle p e h v 2
  obtain ⟨t, ht, kt⟩ := triangle p e h v 0
  let a : e.CompStruct (Edge.id x) (Edge.id x) :=
    Edge.CompStruct.mk s hs (ks 0 (by decide)) (ks 1 (by decide))
  let b : (Edge.id x).CompStruct e (Edge.id x) :=
    Edge.CompStruct.mk t (kt 2 (by decide)) ht (kt 1 (by decide))
  exact ⟨⟨⟨Edge.id x, a, b⟩, rfl⟩, by
    simpa only [homMk_id, Category.comp_id] using homMk_comp_homMk a⟩

end

variable (s : A ⟶ B) (hs : s ≫ p = 𝟙 A)
  (η : B ⊗ Δ[1] ⟶ B) (h₀ : SSet.ι₀ ≫ η = 𝟙 B) (h₁ : SSet.ι₁ ≫ η = p ≫ s)
  (over : η ≫ p = fst B _ ≫ p)
  (fill : ∀ (a : A _⦋0⦌) (d : (∂Δ[2] : SSet) ⟶ B) (b : Δ[2] ⟶ A),
    d ≫ p = (boundary 2).ι ≫ b → d.app _ (boundaryLastVertex 1) = s.app _ a →
    ∃ l : Δ[2] ⟶ B, (boundary 2).ι ≫ l = d ∧ l ≫ p = b)

local notation "w" => (s ▷ Δ[1] ≫ η)
local notation "z" => (SSet.yonedaEquiv (curry (fst A Δ[0] ≫ s)))

include hs h₀ h₁ in
private theorem restrict :
    ∃ E : ((ihom A).obj B).Edge z z, SSet.yonedaEquiv.symm E.edge = curry w := by
  have a : A ◁ stdSimplex.δ (1 : Fin 2) = fst A Δ[0] ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [stdSimplex.δ_one_eq_const]
  have b : A ◁ stdSimplex.δ (0 : Fin 2) = fst A Δ[0] ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [stdSimplex.δ_zero_eq_const]
  refine ⟨Edge.mk (SSet.yonedaEquiv (curry w)) ?_ ?_, Equiv.symm_apply_apply _ _⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, a, Category.assoc,
      ← Category.assoc SSet.ι₀, SSet.ι₀_comp, Category.assoc, h₀, Category.comp_id]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, b, Category.assoc,
      ← Category.assoc SSet.ι₁, SSet.ι₁_comp, Category.assoc, h₁, ← Category.assoc s, hs,
      Category.id_comp]

private theorem evaluate (a : A _⦋0⦌) :
    (evaluation A B a).app _ z = s.app _ a := by
  rw [← SSet.yonedaEquiv_comp]
  have eq : curry (fst A Δ[0] ≫ s) ≫ evaluation A B a = SSet.const (s.app _ a) := by
    rw [PointwiseIsomorphisms.evaluation, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id,
      ← Category.id_comp (curry _), ← lift_whiskerLeft, Category.assoc, ← uncurry_eq,
      uncurry_curry, ← Category.assoc, lift_fst, SSet.const_comp]
  rw [eq, SSet.yonedaEquiv_const]

private theorem component (a : A _⦋0⦌) :
    curry w ≫ evaluation A B a = lift (SSet.const (s.app _ a)) (𝟙 Δ[1]) ≫ η := by
  rw [PointwiseIsomorphisms.evaluation, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id,
    ← Category.id_comp (curry _), ← lift_whiskerLeft, Category.assoc, ← uncurry_eq,
    uncurry_curry, ← Category.assoc, lift_whiskerRight, SSet.const_comp]

include hs h₀ h₁ over fill in
/-- The actual restriction of the vertical cylinder along the section gives
an automorphism of the section. Its components have the degenerate edge
as a two-sided inverse and are identities in the homotopy category. -/
theorem whisker [B.Quasicategory] :
    ∃ E : ((ihom A).obj B).Edge z z, SSet.yonedaEquiv.symm E.edge = curry w ∧
      IsIso (homMk E) ∧ ∀ a : A _⦋0⦌,
        let c := E.map (evaluation A B a)
        SSet.yonedaEquiv.symm c.edge = lift (SSet.const (s.app _ a)) (𝟙 Δ[1]) ≫ η ∧
        SSet.yonedaEquiv.symm c.edge ≫ p = SSet.const a ∧
        (∃ r : c.InvStruct, r.inv = Edge.id _) ∧ homMk c = 𝟙 _ := by
  obtain ⟨E, hE⟩ := restrict p s hs η h₀ h₁
  refine ⟨E, hE, ?_⟩
  refine (and_iff_right_of_imp ?_).mpr ?_
  · intro H
    apply (PointwiseIsomorphisms.isIso_homMk_iff E).mpr
    intro a
    rw [(H a).2.2.2]
    infer_instance
  intro a
  let c := E.map (evaluation A B a)
  have hc : SSet.yonedaEquiv.symm c.edge = lift (SSet.const (s.app _ a)) (𝟙 Δ[1]) ≫ η := by
    unfold c
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hE, component]
  have ha : p.app _ (s.app _ a) = a := ConcreteCategory.congr_hom (congr_app hs _) a
  have hp : SSet.yonedaEquiv.symm c.edge ≫ p = SSet.const a := by
    rw [hc, Category.assoc, over, ← Category.assoc, lift_fst, SSet.const_comp, ha]
  refine ⟨hc, hp, inverse p c ?_ ?_⟩
  · rw [evaluate]
    exact fill a
  · rw [hp, evaluate, ha]

end LeanFormalizations.Quasicategories.VerticalUnit
