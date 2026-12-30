module

import LeanFormalizations.Quasicategories.YonedaInversePasting
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-! A moving coefficient with two endomorphisms and a distinguished nonidentity arrow. -/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.YonedaInversePasting.Regression

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev J := coherentIso.{0}
private abbrev P := I ⊗ J
private abbrev p := fst I J
private abbrev x := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev A := inputs x p
private abbrev S := sections x p
private abbrev ev := pointUndercategorySectionEvaluation p x
private abbrev val := pullback.fst p (SSet.const x : (Δ[0] : SSet.{0}) ⟶ I)
private abbrev label := val ≫ snd I J

private instance : I.Quasicategory := by
  let e := stdSimplex.isoNerve.{0} 1
  constructor
  intro n i f h h'
  obtain ⟨z, hz⟩ := Quasicategory.hornFilling h h' (f ≫ e.hom)
  exact ⟨z ≫ e.inv, by rw [← Category.assoc, ← hz]; simp⟩

private theorem hp : leftFibrations p := by
  rintro _ _ _ ⟨i, _⟩
  exact coherentIso.rlp_cylinder_fst I _ inferInstance

private def center : A ⟶ S :=
  (sectionSpaceHomEquiv p (arrows x) A).symm
    ⟨lift (fst _ A ≫ arrows x) (snd _ A ≫ label), CartesianMonoidalCategory.lift_fst _ _⟩

private theorem normalized : center ≫ ev = 𝟙 A := by
  apply pullback.hom_ext
  · rw [Category.assoc, pointUndercategorySectionEvaluation_fst_eq_family, center,
      Equiv.apply_symm_apply, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerRight_fst_assoc,
        pointUndercategoryIdentity_comp_projection, comp_const]
      exact (pullback.condition (f := p) (g := (SSet.const x : (Δ[0] : SSet.{0}) ⟶ I))).trans
        (SSet.comp_const _ _)
        |>.symm
    · simp [label]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

-- At the source overwrite the value. At the target keep the incoming value.
private def update (b : WalkingIso) : P ⟶ P :=
  lift p ((coherentIso.homEquivVertices _).symm fun z ↦
    if stdSimplex.obj₀Equiv z.1 = 0 then b else z.2.obj 0)

private theorem over (b : WalkingIso) : update b ≫ p = p :=
  CartesianMonoidalCategory.lift_fst _ _

private abbrev g := update WalkingIso.zero
private abbrev h := update WalkingIso.one

private theorem comparisons (f : P ⟶ P) (hf : f ≫ p = p) :
    Nonempty (Comparison x p p f hf center center) := by
  let R := rlp_monomorphisms_pointUndercategorySectionEvaluation p hp x
  let b := vertexFiberMap p p f hf (SSet.const x)
  have ht : b ≫ center ≫ ev = b := by rw [normalized, Category.comp_id]
  have hs : (center ≫ sectionSpacePostcompose p p f hf (arrows x)) ≫ ev = b := by
    rw [Category.assoc, sectionSpacePostcompose_pointUndercategorySectionEvaluation,
      ← Category.assoc, normalized, Category.id_comp]
  obtain ⟨H, h₀, h₁, he⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms R
    ((Category.assoc _ _ _).trans ht) hs
  exact ⟨⟨H, h₀, h₁, he⟩⟩

private theorem composite : (g ≫ h) ≫ p = p := by rw [Category.assoc, over, over]
private abbrev u := vertexFiberMap p p g (over .zero) (SSet.const x)
private abbrev v := vertexFiberMap p p h (over .one) (SSet.const x)
private abbrev m := sectionSpacePostcompose p p g (over .zero) (arrows x)
private abbrev n := sectionSpacePostcompose p p h (over .one) (arrows x)

private def a : (Δ[0] : SSet.{0}) ⟶ A := pullback.lift
  (lift (SSet.const x) (SSet.const coherentIso.x₁)) (𝟙 _) (by
    rw [Category.id_comp]
    exact CartesianMonoidalCategory.lift_fst _ _)

private def arrow : (joinExtensions (SSet.const x : (Δ[0] : SSet.{0}) ⟶ I)) _⦋0⦌ :=
  (joinExtensionsSimplexEquiv (SSet.const x : (Δ[0] : SSet.{0}) ⟶ I) ⦋0⦌).symm
    ⟨(simplicialJoinStdIso 0 0).hom, by
      rw [simplicialJoinStdIso_zero_zero_inl, stdSimplex.δ_one_eq_const]⟩

private theorem arrow_end : (arrows x).app (op ⦋0⦌) arrow = stdSimplex.obj₀Equiv.symm 1 := by
  change SSet.yonedaEquiv (simplicialJoinInr Δ[0] Δ[0] ≫ (simplicialJoinStdIso 0 0).hom) = _
  rw [simplicialJoinStdIso_zero_zero_inr, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]

private abbrev pt := stdSimplex.obj₀Equiv.symm (0 : Fin 1)

private def observe (f : (Δ[0] : SSet.{0}) ⟶ J) :=
  coherentIso.homEquivVertices _ f pt

private theorem overwrite (b : WalkingIso) (f : (Δ[0] : SSet.{0}) ⟶ A) :
    observe (f ≫ vertexFiberMap p p (update b) (over b) (SSet.const x) ≫ label) = b := by
  rw [label, vertexFiberMap, val, pullback.lift_fst_assoc, Category.assoc, update,
    CartesianMonoidalCategory.lift_snd, observe, coherentIso.homEquivVertices_comp_apply,
    coherentIso.homEquivVertices_comp_apply, Equiv.apply_symm_apply]
  have hx : ((f ≫ val).app _ pt).1 = x := by
    have e : (f ≫ val) ≫ p = SSet.const x := by
      rw [Category.assoc, val, pullback.condition, comp_const, comp_const]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) pt
  change (if stdSimplex.obj₀Equiv ((f ≫ val).app _ pt).1 = 0 then b
    else ((f ≫ val).app _ pt).2.obj 0) = _
  rw [hx, x, Equiv.apply_symm_apply, ite_eq_left rfl]

private theorem order : u ≫ v ≠ v ≫ u := by
  intro e
  have he := congrArg (fun z ↦ observe (a ≫ z ≫ label)) e
  change observe (a ≫ (u ≫ v) ≫ label) = observe (a ≫ (v ≫ u) ≫ label) at he
  rw [Category.assoc, ← Category.assoc a, overwrite, Category.assoc, ← Category.assoc a v,
    overwrite] at he
  contradiction

private def read (s : A ⟶ S) : WalkingIso :=
  observe (lift (SSet.const arrow) a ≫ (sectionSpaceHomEquiv p (arrows x) A s).val ≫ snd I J)

private theorem direct : read ((u ≫ v) ≫ center) = .one := by
  rw [read, sectionSpaceHomEquiv_comp_parameter, center, Equiv.apply_symm_apply,
    Category.assoc, CartesianMonoidalCategory.lift_snd,
    CartesianMonoidalCategory.whiskerLeft_snd_assoc, ← Category.assoc,
    CartesianMonoidalCategory.lift_snd, Category.assoc, ← Category.assoc a, overwrite]

private theorem retain (f : (Δ[0] : SSet.{0}) ⟶ P)
    (hf : f ≫ p = SSet.const (stdSimplex.obj₀Equiv.symm 1)) (b : WalkingIso) :
    observe (f ≫ update b ≫ snd I J) = observe (f ≫ snd I J) := by
  rw [update, CartesianMonoidalCategory.lift_snd, observe, observe,
    coherentIso.homEquivVertices_comp_apply, Equiv.apply_symm_apply]
  have hx : (f.app _ pt).1 = stdSimplex.obj₀Equiv.symm 1 := by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) pt
    exact e
  change (if stdSimplex.obj₀Equiv (f.app _ pt).1 = 0 then b
    else (f.app _ pt).2.obj 0) = _
  rw [hx, Equiv.apply_symm_apply]
  rfl

private abbrev Y (s : A ⟶ S) :=
  lift (SSet.const arrow) a ≫ (sectionSpaceHomEquiv p (arrows x) A s).val

private theorem atTarget (s : A ⟶ S) (b : WalkingIso) :
    read (s ≫ sectionSpacePostcompose p p (update b) (over b) (arrows x)) = read s := by
  have ht : Y s ≫ p = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [Y, Category.assoc, (sectionSpaceHomEquiv p (arrows x) A s).property,
      ← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp, arrow_end]
  rw [read, sectionSpaceHomEquiv_comp_postcompose, Category.assoc, ← Category.assoc]
  exact retain _ ht b

private theorem middle : read ((u ≫ center) ≫ n) = .zero := by
  rw [atTarget, read, sectionSpaceHomEquiv_comp_parameter, center, Equiv.apply_symm_apply,
    Category.assoc, CartesianMonoidalCategory.lift_snd,
    CartesianMonoidalCategory.whiskerLeft_snd_assoc, ← Category.assoc,
    CartesianMonoidalCategory.lift_snd, overwrite]

private theorem last : read ((center ≫ m) ≫ n) = .one := by
  rw [atTarget, atTarget, read, center, Equiv.apply_symm_apply]
  dsimp only
  rw [CartesianMonoidalCategory.lift_snd, ← Category.assoc,
    CartesianMonoidalCategory.lift_snd, label, a, val, pullback.lift_fst_assoc,
    CartesianMonoidalCategory.lift_snd]
  rfl

-- The middle label differs from both ends. Reversing the coefficient order
-- also changes the map on the actual input fiber.
private theorem moving : ∃ T : (Δ[2] : SSet.{0}) ⊗ A ⟶ S,
    (∃ (G : Comparison x p p g (over .zero) center center)
       (H : Comparison x p p h (over .one) center center)
       (K : Comparison x p p (g ≫ h) composite center center),
      stdSimplex.δ (2 : Fin 3) ▷ A ≫ T = Δ[1] ◁ u ≫ traceEdge H.path ∧
      stdSimplex.δ (0 : Fin 3) ▷ A ≫ T = traceEdge G.path ≫ n ∧
      stdSimplex.δ (1 : Fin 3) ▷ A ≫ T = traceEdge K.path) ∧
    T ≫ ev = snd _ A ≫ u ≫ v ∧ u ≫ v ≠ v ≫ u ∧
    read ((u ≫ v) ≫ center) ≠ read ((u ≫ center) ≫ n) ∧
    read ((u ≫ center) ≫ n) ≠ read ((center ≫ m) ≫ n) := by
  obtain ⟨G⟩ := comparisons g (over .zero)
  obtain ⟨H⟩ := comparisons h (over .one)
  obtain ⟨K⟩ := comparisons (g ≫ h) composite
  obtain ⟨T, e₂, e₀, e₁, he⟩ := pasting x p p p g h (over .zero) (over .one)
    center center center hp G H K
  refine ⟨T, ⟨G, H, K, e₂, e₀, e₁⟩, ?_, order, ?_, ?_⟩
  · rw [he, u, v, vertexFiberMap_comp]
  · rw [direct, middle]
    decide
  · rw [middle, last]
    decide

#print axioms pasting
#print axioms moving
#print axioms normalized
#print axioms comparisons
#print axioms direct
#print axioms middle
#print axioms last
#print axioms order

end
end LeanFormalizations.Quasicategories.YonedaInversePasting.Regression
