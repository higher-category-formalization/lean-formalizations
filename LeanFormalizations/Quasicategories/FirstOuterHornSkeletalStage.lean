module

public import LeanFormalizations.Quasicategories.FirstOuterHornPrismAttachment
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Simultaneous first outer horn attachments

The positive-simplex prism extension also gives the entire stage of
a skeletal induction. The tensor preserves coproducts and the
attaching pushout. Using its actual coproduct injections gives
compatibility with each old boundary and retains the original horn.
See HTT Proposition 4.2.1.2 for the comparison under construction
and Riehl–Verity Proposition D.4.6 and Corollary D.4.16 for the horn input.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

noncomputable section

private def tensorLeftSigmaCocone {I : Type u} (D : SSet.{u}) (U : I → SSet.{u})
    {X : SSet.{u}} (maps : (i : I) → D ⊗ U i ⟶ X) :
    Cocone (Discrete.functor U ⋙ tensorLeft D) where
  pt := X
  ι := Discrete.natTrans fun i ↦ maps i.as

private def tensorLeftSigmaDesc {I : Type u} (D : SSet.{u}) (U : I → SSet.{u})
    {X : SSet.{u}} (maps : (i : I) → D ⊗ U i ⟶ X) :
    D ⊗ ∐ U ⟶ X :=
  (isColimitOfPreserves (tensorLeft D) (colimit.isColimit (Discrete.functor U))).desc
    (tensorLeftSigmaCocone D U maps)

private theorem tensorLeftSigmaDesc_ι {I : Type u} (D : SSet.{u}) (U : I → SSet.{u})
    {X : SSet.{u}} (maps : (i : I) → D ⊗ U i ⟶ X) (i : I) :
    (D ◁ Sigma.ι U i) ≫ tensorLeftSigmaDesc D U maps = maps i :=
  (isColimitOfPreserves (tensorLeft D) (colimit.isColimit (Discrete.functor U))).fac
    (tensorLeftSigmaCocone D U maps) ⟨i⟩

private theorem tensorLeftSigma_hom_ext {I : Type u} (D : SSet.{u}) (U : I → SSet.{u})
    {X : SSet.{u}} {f g : D ⊗ ∐ U ⟶ X}
    (h : ∀ i, (D ◁ Sigma.ι U i) ≫ f = (D ◁ Sigma.ι U i) ≫ g) : f = g := by
  apply (isColimitOfPreserves (tensorLeft D) (colimit.isColimit (Discrete.functor U))).hom_ext
  rintro ⟨i⟩
  exact h i

/-- Extend the actual first outer two-horn while attaching a coproduct of
positive simplices. The extension restricts to both supplied maps. -/
theorem exists_firstOuterTwoHorn_extension_of_attach_family {I : Type u} {K P X : SSet.{u}}
    [X.Quasicategory] {n : ℕ}
    (b : (∐ fun _ : I ↦ (boundary (n + 1) : SSet.{u})) ⟶ K) (j : K ⟶ P)
    (k : (∐ fun _ : I ↦ (Δ[n + 1] : SSet.{u})) ⟶ P)
    (push : IsPushout b (Limits.Sigma.map fun _ : I ↦ (boundary (n + 1)).ι) j k)
    (f : ((horn 2 0 : SSet.{u}) ⊗ P) ⟶ X) (old : ((Δ[2] : SSet.{u}) ⊗ K) ⟶ X)
    (hOld : ((horn 2 0).ι ▷ K) ≫ old = (horn 2 0 : SSet.{u}) ◁ j ≫ f)
    (hCorner : ∀ i : I, Nonempty (Edge.mk' ((((horn 2 0 : SSet.{u}) ◁
      (Sigma.ι (fun _ : I ↦ (Δ[n + 1] : SSet.{u})) i ≫ k)) ≫ f).app (op ⦋1⦌)
        (firstOuterTwoHornPrismHornCorner.{u} n))).InvStruct) :
    ∃ g : ((Δ[2] : SSet.{u}) ⊗ P) ⟶ X,
      ((Δ[2] : SSet.{u}) ◁ j) ≫ g = old ∧ ((horn 2 0).ι ▷ P) ≫ g = f := by
  let H := horn.{u} 2 0
  let B := boundary.{u} (n + 1)
  let time := (Δ[2] : SSet.{u})
  let U : I → SSet.{u} := fun _ ↦ B
  let V : I → SSet.{u} := fun _ ↦ Δ[n + 1]
  let bCell (i : I) := Sigma.ι U i ≫ b
  let kCell (i : I) := Sigma.ι V i ≫ k
  have commCell (i : I) : bCell i ≫ j = B.ι ≫ kCell i := by
    simp only [bCell, kCell, Category.assoc]
    rw [push.w, Limits.Sigma.ι_map_assoc]
  have cells (i : I) :
      ∃ d : time ⊗ Δ[n + 1] ⟶ X, (time ◁ B.ι) ≫ d = (time ◁ bCell i) ≫ old ∧
        (H.ι ▷ (Δ[n + 1] : SSet.{u})) ≫ d = ((H : SSet.{u}) ◁ kCell i) ≫ f := by
    refine exists_firstOuterTwoHorn_extension_of_attach (IsPushout.of_id_fst (f := B.ι))
      (((H : SSet.{u}) ◁ kCell i) ≫ f) ((time ◁ bCell i) ≫ old) ?_ ?_
    · rw [← whisker_exchange_assoc, hOld, ← whiskerLeft_comp_assoc, commCell, whiskerLeft_comp_assoc]
    · have head : ((H : SSet.{u}) ◁ 𝟙 (Δ[n + 1] : SSet.{u})) ≫ ((H : SSet.{u}) ◁ kCell i) ≫ f =
          ((H : SSet.{u}) ◁ kCell i) ≫ f := by simp
      rw [head]
      exact hCorner i
  let d (i : I) := (cells i).choose
  let side := tensorLeftSigmaDesc time V d
  have compatible : (time ◁ Limits.Sigma.map (fun _ : I ↦ B.ι)) ≫ side = (time ◁ b) ≫ old := by
    apply tensorLeftSigma_hom_ext time U
    intro i
    rw [← whiskerLeft_comp_assoc, Limits.Sigma.ι_map, whiskerLeft_comp_assoc, tensorLeftSigmaDesc_ι,
      (cells i).choose_spec.1, ← whiskerLeft_comp_assoc]
  let square := (tensorLeft time).map_isPushout push
  let g := square.desc old side compatible.symm
  have hj : (time ◁ j) ≫ g = old := square.inl_desc _ _ _
  have hk : (time ◁ k) ≫ g = side := square.inr_desc _ _ _
  refine ⟨g, hj, ?_⟩
  apply ((tensorLeft (H : SSet.{u})).map_isPushout push).hom_ext
  · change ((H : SSet.{u}) ◁ j) ≫ (H.ι ▷ P) ≫ g = ((H : SSet.{u}) ◁ j) ≫ f
    rw [whisker_exchange_assoc, hj]
    exact hOld
  · change ((H : SSet.{u}) ◁ k) ≫ (H.ι ▷ P) ≫ g = ((H : SSet.{u}) ◁ k) ≫ f
    rw [whisker_exchange_assoc, hk]
    apply tensorLeftSigma_hom_ext (H : SSet.{u}) V
    intro i
    rw [whisker_exchange_assoc, tensorLeftSigmaDesc_ι, (cells i).choose_spec.2,
      ← whiskerLeft_comp_assoc]

end

end LeanFormalizations.Quasicategories
