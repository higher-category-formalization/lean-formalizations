module

public import LeanFormalizations.Quasicategories.FirstOuterHornPrism
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Gluing a first outer two-horn lift across an attached simplex

The first outer horn prism fills over an attached positive simplex when
the initial edge at its initial vertex is invertible. Gluing through
the tensored pushout preserves the entire given horn and the previous
extension. This is the cellwise step in the pointwise equivalence
argument toward HTT Proposition 4.2.1.2, using outer horn lifting as
in Riehl–Verity Corollary D.4.16.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

noncomputable section

/-- The corner in the horn arm of the actual first outer two-horn prism. -/
def firstOuterTwoHornPrismHornCorner (n : ℕ) :
    ((horn 2 0 : SSet.{u}) ⊗ Δ[n + 1]) _⦋1⦌ :=
  (horn.edge 2 0 0 1 (Fin.zero_le _) (by decide),
    stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋n + 1⦌ 0))

/-- The base coordinate of the actual prism corner is the constant edge at vertex zero. -/
theorem firstOuterTwoHornPrismHornCorner_snd (n : ℕ) :
    (firstOuterTwoHornPrismHornCorner.{u} n).2 =
      (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0) := by
  unfold firstOuterTwoHornPrismHornCorner
  rfl

private theorem firstOuterTwoHornPrismHornCorner_ι (n : ℕ) :
    (Subcomplex.unionProd.ι₂ (horn 2 0) (boundary (n + 1))).app (op ⦋1⦌)
        (firstOuterTwoHornPrismHornCorner.{u} n) = firstOuterHornPrismCorner 1 n := by
  apply Subtype.ext
  rw [firstOuterHornPrismCorner_val]
  apply Prod.ext
  · apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  · rfl

/-- Extend the first outer two-horn over the actual pushout attaching a positive
simplex, preserving the previous extension and the supplied horn. -/
theorem exists_firstOuterTwoHorn_extension_of_attach {K P X : SSet.{u}} [X.Quasicategory]
    {n : ℕ} {b : (boundary (n + 1) : SSet.{u}) ⟶ K} {j : K ⟶ P}
    {k : (Δ[n + 1] : SSet.{u}) ⟶ P}
    (push : IsPushout b (boundary (n + 1)).ι j k)
    (f : ((horn 2 0 : SSet.{u}) ⊗ P) ⟶ X) (old : ((Δ[2] : SSet.{u}) ⊗ K) ⟶ X)
    (hOld : ((horn 2 0).ι ▷ K) ≫ old = (horn 2 0 : SSet.{u}) ◁ j ≫ f)
    (hCorner : Nonempty (Edge.mk' ((((horn 2 0 : SSet.{u}) ◁ k) ≫ f).app (op ⦋1⦌)
      (firstOuterTwoHornPrismHornCorner.{u} n))).InvStruct) :
    ∃ g : ((Δ[2] : SSet.{u}) ⊗ P) ⟶ X,
      ((Δ[2] : SSet.{u}) ◁ j) ≫ g = old ∧ ((horn 2 0).ι ▷ P) ≫ g = f := by
  let H := horn.{u} 2 0
  let B := boundary.{u} (n + 1)
  let h := (H : SSet.{u}) ◁ k ≫ f
  let edgeBoundary := (Δ[2] : SSet.{u}) ◁ b ≫ old
  let prism := Subcomplex.unionProd.isPushout H B
  have compatible : (H.ι ▷ (B : SSet.{u})) ≫ edgeBoundary = ((H : SSet.{u}) ◁ B.ι) ≫ h := by
    dsimp only [edgeBoundary, h]
    rw [← whisker_exchange_assoc, hOld, ← whiskerLeft_comp_assoc, push.w, whiskerLeft_comp_assoc]
  let side := prism.desc edgeBoundary h compatible
  let : Quasicategory (⊤_ SSet.{u}) :=
    (quasicategory_iff_innerFibration _).2 (by
      let : IsIso (terminal.from (⊤_ SSet.{u})) :=
        ⟨⟨𝟙 _, terminal.hom_ext _ _, terminal.hom_ext _ _⟩⟩
      exact ⟨innerFibrations.of_isIso _⟩)
  let : InnerFibration (terminal.from X) := (quasicategory_iff_innerFibration X).1 inferInstance
  let square : CommSq side (H.unionProd B).ι (terminal.from X) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  have sideCorner : Nonempty (Edge.mk' (side.app (op ⦋1⦌) (firstOuterHornPrismCorner 1 n))).InvStruct := by
    have he := ConcreteCategory.congr_hom (congr_app (prism.inr_desc edgeBoundary h compatible) (op ⦋1⦌))
      (firstOuterTwoHornPrismHornCorner.{u} n)
    change side.app _ ((Subcomplex.unionProd.ι₂ H B).app _ (firstOuterTwoHornPrismHornCorner n)) =
      h.app _ (firstOuterTwoHornPrismHornCorner n) at he
    rw [firstOuterTwoHornPrismHornCorner_ι] at he
    rw [he]
    exact hCorner
  obtain ⟨fill⟩ := (hasLift_firstOuterHornPrism_of_invStruct (terminal.from X) 1 n square sideCorner).exists_lift
  have fleft : ((Δ[2] : SSet.{u}) ◁ B.ι) ≫ fill.l = edgeBoundary := by
    rw [← Subcomplex.unionProd.ι₁_ι_assoc, fill.fac_left]
    exact prism.inl_desc _ _ _
  have fright : (H.ι ▷ (Δ[n + 1] : SSet.{u})) ≫ fill.l = h := by
    rw [← Subcomplex.unionProd.ι₂_ι_assoc, fill.fac_left]
    exact prism.inr_desc _ _ _
  let newPush := (tensorLeft (Δ[2] : SSet.{u})).map_isPushout push
  let g := newPush.desc old fill.l fleft.symm
  have hj : ((Δ[2] : SSet.{u}) ◁ j) ≫ g = old := newPush.inl_desc _ _ _
  have hk : ((Δ[2] : SSet.{u}) ◁ k) ≫ g = fill.l := newPush.inr_desc _ _ _
  refine ⟨g, hj, ?_⟩
  apply ((tensorLeft (H : SSet.{u})).map_isPushout push).hom_ext
  · change ((H : SSet.{u}) ◁ j) ≫ (H.ι ▷ P) ≫ g = ((H : SSet.{u}) ◁ j) ≫ f
    rw [whisker_exchange_assoc, hj]
    exact hOld
  · change ((H : SSet.{u}) ◁ k) ≫ (H.ι ▷ P) ≫ g = ((H : SSet.{u}) ◁ k) ≫ f
    rw [whisker_exchange_assoc, hk]
    exact fright

end

end LeanFormalizations.Quasicategories
