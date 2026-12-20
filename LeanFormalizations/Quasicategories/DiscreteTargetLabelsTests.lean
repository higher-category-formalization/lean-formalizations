module

import LeanFormalizations.Quasicategories.DiscreteTargetLabels
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory HomotopicalAlgebra SSet Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.DiscreteTargetLabelsTests

open DiscreteTargetLabels
noncomputable section

private abbrev L := disc Bool
private abbrev I := (Δ[1] : SSet.{0})
private abbrev O := (Δ[0] : SSet.{0})
private abbrev K := I ⊗ L
private abbrev sheet (b : Bool) : I ⟶ K := lift (𝟙 I) (SSet.const (Y := L) b)
private abbrev readLabel : π₀ L → Bool := (labelEquiv L Bool).symm (𝟙 L)
private abbrev toggle (b : Bool) : L ⟶ L :=
  (SimplicialObject.const (Type 0)).map (TypeCat.ofHom (fun x : Bool ↦ xor x b))
private def table : K ⟶ disc (π₀ L → Bool) where
  app _ := TypeCat.ofHom fun p c ↦ xor (readLabel c) p.2
  naturality _ _ _ := rfl
private def family : K ⟶ (ihom L).obj L := table ≫ (internalHomIso L Bool).hom

-- On one copy of the edge the family acts by identity, on the other by negation.
private theorem onSheet (b : Bool) : sheet b ≫ family = toUnit I ≫ curry' (toggle b) := by
  rw [family, ← point_eq, ← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ (internalHomIso L Bool).hom)
  apply discrete_ext; intro k
  funext c; obtain ⟨x, rfl⟩ := π₀.mk_surjective c; rfl

example {n : SimplexCategoryᵒᵖ} (t : I.obj n) (x b : Bool) :
    (uncurry family).app n (x, t, b) = xor x b :=
  uncurry_family (X := L) (K := K) (T := Bool) table (d := n) x (t, b)

-- The chosen ambient edge runs along the true sheet, not a constant edge at its
-- source. The lifted simplex projects onto that *whole* edge of the parameter.
example : let j := (horn.{0} 1 0).ι
    let k := pullback.fst family (curry' (toggle true))
    ∃ (h : (Λ[1, 0] : SSet.{0}) ⟶ labelFibre family (toggle true)) (l : I ⟶ labelFibre family (toggle true)),
      h ≫ k = j ≫ sheet true ∧ j ≫ l = h ∧ l ≫ k = sheet true ∧ (l ≫ k) ≫ fst I L = 𝟙 I := by
  intro j k
  let h : (Λ[1, 0] : SSet.{0}) ⟶ labelFibre family (toggle true) :=
    pullback.lift (j ≫ sheet true) (toUnit _) (by
      rw [Category.assoc, onSheet, ← Category.assoc]
      exact congrArg (· ≫ curry' (toggle true)) (toUnit_unique _ _))
  have hf : h ≫ k = j ≫ sheet true := pullback.lift_fst ..
  obtain ⟨l, ht, he⟩ := lift_horn family (toggle true) 0 h (sheet true) hf
  exact ⟨h, l, hf, ht, he, (congrArg (· ≫ fst I L) he).trans (lift_fst ..)⟩

-- Merely Kan is insufficient. The target below is the exponential into the Kan
-- walking-isomorphism nerve. Its edge starts at the chosen constant function but
-- ends at a different function, so the strict fibre cannot retain this ambient edge.
private abbrev J := coherentIso.{0}
private instance : J.KanComplex := (modelCategoryQuillen.fibration_iff _).2
  (MorphismProperty.antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from)
private abbrev Z := (ihom L).obj J
private abbrev chosen : 𝟙_ SSet.{0} ⟶ Z := curry' (SSet.const (X := L) coherentIso.x₀)
private abbrev F := pullback (𝟙 Z) chosen
private abbrev edge : I ⟶ J := SSet.yonedaEquiv.symm coherentIso.hom.edge
private abbrev src : O ⟶ I := stdSimplex.δ 1
private def move : I ⟶ Z := curry (snd L I ≫ edge)

private theorem leftFace : src ≫ move = toUnit O ≫ chosen := by
  have w : src ≫ edge = SSet.const coherentIso.x₀ := by
    rw [src, edge, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]
  apply uncurry_injective
  rw [move, uncurry_natural_left, uncurry_curry, chosen, curry', uncurry_natural_left, uncurry_curry,
    whiskerLeft_snd_assoc, w, SSet.comp_const, SSet.comp_const, SSet.comp_const]

example : Z.KanComplex ∧ ∃ h : O ⟶ F, h ≫ pullback.fst (𝟙 Z) chosen = src ≫ move ∧
    ¬ ∃ l : I ⟶ F, l ≫ pullback.fst (𝟙 Z) chosen = move := by
  refine ⟨inferInstance, pullback.lift (src ≫ move) (toUnit O) ((Category.comp_id _).trans leftFace),
    pullback.lift_fst .., ?_⟩
  rintro ⟨l, hl⟩
  have e : (l ≫ pullback.snd (𝟙 Z) chosen) ≫ chosen = move := by
    rw [Category.assoc, ← pullback.condition, Category.comp_id, hl]
  let m := l ≫ pullback.snd (𝟙 Z) chosen
  have ee := congrArg uncurry e
  change uncurry (m ≫ curry ((ρ_ L).hom ≫ SSet.const coherentIso.x₀)) =
    uncurry (curry (snd L I ≫ edge)) at ee
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry] at ee
  let t := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
  have h := congrArg (fun m : L ⊗ I ⟶ J ↦ ((m.app (op ⦋0⦌) (false, t)).obj 0).as.down) ee
  exact Bool.false_ne_true h

end
end LeanFormalizations.Quasicategories.DiscreteTargetLabelsTests
