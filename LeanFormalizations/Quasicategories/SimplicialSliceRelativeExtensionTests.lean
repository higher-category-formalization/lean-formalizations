module

import LeanFormalizations.Quasicategories.SimplicialSliceRelativeExtension
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.SimplicialSliceRelativeExtensionTests

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory simplicialSliceMonoidalClosed

private abbrev overPoint (X : SSet.{0}) : Over (Δ[0] : SSet.{0}) :=
  Over.mk (stdSimplex.isTerminalObj₀.from X)

private def overPointMap {X Y : SSet.{0}} (f : X ⟶ Y) : overPoint X ⟶ overPoint Y :=
  Over.homMk f (stdSimplex.isTerminalObj₀.hom_ext _ _)

private abbrev A := overPoint (Δ[0] : SSet.{0})
private abbrev B := overPoint (Δ[1] : SSet.{0})
private abbrev C := overPoint coherentIso.{0}

private def i : A ⟶ B := overPointMap (stdSimplex.δ (1 : Fin 2))
private def u₀ : A ⟶ C := overPointMap (SSet.const coherentIso.x₀)

private def edge (b : Bool) : B ⟶ C :=
  overPointMap (if b then SSet.yonedaEquiv.symm coherentIso.hom.edge
    else SSet.const coherentIso.x₀)

private theorem source (b : Bool) : i ≫ edge b = u₀ := by
  apply Over.OverMorphism.ext
  change stdSimplex.δ (1 : Fin 2) ≫
    (if b then SSet.yonedaEquiv.symm coherentIso.hom.edge else SSet.const coherentIso.x₀) =
      SSet.const coherentIso.x₀
  cases b
  · exact SSet.comp_const _ _
  · change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]

private def family (b : Bool) :
    {h : B ⊗ B ⟶ C // (i ▷ B) ≫ h = fst A B ≫ u₀} :=
  ⟨fst _ _ ≫ edge b, by
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, source]⟩

private def classify (b : Bool) : B ⟶ simplicialSliceRelativeExtension i u₀ :=
  (simplicialSliceRelativeExtensionHomEquiv i u₀ B).symm (family b)

-- The constant and forward edges both start at zero, and finish at different vertices.
example : classify false ≠ classify true := by
  intro eq
  have eqFamily : fst B B ≫ edge false = fst B B ≫ edge true :=
    congrArg Subtype.val ((simplicialSliceRelativeExtensionHomEquiv i u₀ B).symm.injective eq)
  have eqEdge : edge false = edge true := by
    simpa only [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp] using
      congrArg (fun h ↦ lift (𝟙 B) (𝟙 B) ≫ h) eqFamily
  have ends := congrArg (fun h ↦ stdSimplex.δ (0 : Fin 2) ≫ Over.Hom.left h) eqEdge
  change stdSimplex.δ (0 : Fin 2) ≫ SSet.const coherentIso.x₀ =
    stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge at ends
  rw [SSet.comp_const, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq,
    SSet.yonedaEquiv_symm_zero] at ends
  have vertices := congrArg (fun h : (Δ[0] : SSet.{0}) ⟶ coherentIso.{0} ↦
    WalkingIso.equivBool ((SSet.yonedaEquiv h).obj 0)) ends
  simp only [SSet.yonedaEquiv_const] at vertices
  exact Bool.false_ne_true vertices

-- Restriction of the interval parameter to its source vertex gives the actual
-- comparison square of both chosen pullbacks.
example (b : Bool) :
    (simplicialSliceRelativeExtensionBaseChangeEquiv i u₀ A (i ≫ classify b)).1.left ≫
      (C ◁ i).left =
    (B ◁ i).left ≫ (simplicialSliceRelativeExtensionBaseChangeEquiv i u₀ B (classify b)).1.left :=
  simplicialSliceRelativeExtensionBaseChangeEquiv_precomp i u₀ i (classify b)

-- Recover the restricted family from the first projection of that pullback.
example (b : Bool) :
    (simplicialSliceRelativeExtensionBaseChangeEquiv i u₀ A (i ≫ classify b)).1.left ≫
      pullback.fst C.hom A.hom =
    pullback.fst B.hom A.hom ≫ (edge b).left := by
  rw [simplicialSliceRelativeExtensionBaseChangeEquiv_fst,
    simplicialSliceRelativeExtensionHomEquiv_precomp]
  have h :
      (simplicialSliceRelativeExtensionHomEquiv i u₀ B (classify b)).1 = fst B B ≫ edge b :=
    congrArg Subtype.val ((simplicialSliceRelativeExtensionHomEquiv i u₀ B).apply_symm_apply
      (family b))
  rw [h, Over.comp_left, Over.comp_left, Over.fst_left, Over.whiskerLeft_left_fst_assoc]

end

end LeanFormalizations.Quasicategories.SimplicialSliceRelativeExtensionTests
