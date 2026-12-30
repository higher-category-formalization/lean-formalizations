module

import LeanFormalizations.Quasicategories.CovariantLiftUniqueness
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Covariant uniqueness on the walking arrow with a moving target

The label at time t is z contracted along t from the source of the
walking isomorphism to z. The chosen transport holds the label constant.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.CovariantUniqueness.Regression

open SimplicialMappingPath
noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev J := coherentIso.{0}
private abbrev X := I ⊗ J
private abbrev p := fst I J
private abbrev e := 𝟙 I
private abbrev L := sectionSpace p e
private abbrev U := pullback p (stdSimplex.δ (1 : Fin 2) ≫ e)
private abbrev V := pullback p (stdSimplex.δ (0 : Fin 2) ≫ e)
private abbrev l := edgeSectionEvaluation p e 1
private abbrev r := edgeSectionEvaluation p e 0
private abbrev value (i : Fin 2) := pullback.fst p (stdSimplex.δ i ≫ e) ≫ snd I J

private theorem hp : leftFibrations p := by
  rintro _ _ _ ⟨i, _⟩
  exact coherentIso.rlp_cylinder_fst I _ inferInstance

private def prism {K : SSet.{0}} (w : I ⊗ K ⟶ J) : K ⟶ L :=
  (sectionSpaceHomEquiv p e K).symm
    ⟨lift (fst I K ≫ e) w, CartesianMonoidalCategory.lift_fst _ _⟩

private theorem restrict {K : SSet.{0}} (w : I ⊗ K ⟶ J) (i : Fin 2) :
    prism w ≫ edgeSectionEvaluation p e i ≫ value i =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ stdSimplex.δ i ▷ K ≫ w := by
  rw [value, ← Category.assoc, ← Category.assoc, Category.assoc (prism w) _ (pullback.fst _ _),
      edgeSectionEvaluation_fst_eq_family,
      prism, Equiv.apply_symm_apply, Category.assoc, Category.assoc,
      CartesianMonoidalCategory.lift_snd]

private def flat : U ⟶ L := prism (snd I U ≫ value 1)

private theorem flat_label (i : Fin 2) :
    flat ≫ edgeSectionEvaluation p e i ≫ value i = value 1 := by
  rw [flat, restrict, CartesianMonoidalCategory.whiskerRight_snd_assoc,
    CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]

private theorem normalized : flat ≫ l = 𝟙 U := by
  apply pullback.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · change (flat ≫ l) ≫ pullback.fst _ _ ≫ p = 𝟙 U ≫ pullback.fst _ _ ≫ p
      rw [pullback.condition, Category.assoc, Category.id_comp]
      simp only [stdSimplex.δ_one_eq_const, Category.comp_id, SSet.comp_const]
    · rw [Category.assoc, Category.id_comp]
      exact flat_label 1
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private def family : J ⟶ L :=
  let k : I ⟶ J := SSet.yonedaEquiv.symm coherentIso.hom.edge
  prism (lift (snd I J) (fst I J ≫ k) ≫ coherentIso.sourceContraction)

private theorem varying_faces :
    family ≫ l ≫ value 1 = SSet.const coherentIso.x₀ ∧ family ≫ r ≫ value 0 = 𝟙 J := by
  let k : I ⟶ J := SSet.yonedaEquiv.symm coherentIso.hom.edge
  have step (i : Fin 2) :
      family ≫ edgeSectionEvaluation p e i ≫ value i =
        lift (𝟙 J) (SSet.const (SSet.yonedaEquiv (stdSimplex.δ i ≫ k))) ≫
          coherentIso.sourceContraction := by
    dsimp only [family]
    rw [restrict, ← Category.assoc _ (lift _ _), ← Category.assoc]
    congr 1
  have a := step 1
  have b := step 0
  dsimp only [k] at a b
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq,
    Equiv.apply_symm_apply, coherentIso.sourceContraction_equations.1] at a
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq,
    Equiv.apply_symm_apply, coherentIso.sourceContraction_equations.2.1] at b
  exact ⟨a, b⟩

private instance kanJ : J.KanComplex :=
  (SSet.modelCategoryQuillen.fibration_iff _).2 fun _ _ j hj ↦
    coherentIso.rlp_terminal_from j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj)

private abbrev input := family ≫ l
private abbrev output := family ≫ r
private abbrev points := lift input output
private abbrev witness : J ⟶ pullback (atEnds l r) points :=
  pullback.lift family (𝟙 J) (by
    apply CartesianMonoidalCategory.hom_ext <;> simp [atEnds, points, input, output])

-- The two end projections here are computed on the prescribed map after
-- strict base change, with the actual section retained.
private theorem moving :
    ∃ c : Choice l, c.center = flat ∧
      HasSimplicialHomotopyInverse
        (kanPullbackMapOver (c.total r) (c.total_ends r) points) ∧
      ∃ h : J ⟶ paths V,
        witness ≫ kanPullbackMapOver (c.total r) (c.total_ends r) points ≫
          pullback.fst (based (c.transport r)) points ≫ path (c.transport r) = h ∧
        h ≫ arrowEndpoint V 0 ≫ value 0 = SSet.const coherentIso.x₀ ∧
        h ≫ arrowEndpoint V 1 ≫ value 0 = 𝟙 J ∧
        h ≫ arrowEndpoint V 0 ≠ h ≫ arrowEndpoint V 1 := by
  obtain ⟨c, hc⟩ := exists_choice p hp e flat normalized
  let h := family ≫ c.projected r
  have h₀ : h ≫ arrowEndpoint V 0 ≫ value 0 = SSet.const coherentIso.x₀ := by
    dsimp only [h]
    rw [Category.assoc, ← Category.assoc _ (arrowEndpoint V 0), c.projected_start,
      Choice.transport, hc, Category.assoc, Category.assoc, show flat ≫ r ≫ value 0 = _ from flat_label 0]
    exact varying_faces.1
  have h₁ : h ≫ arrowEndpoint V 1 ≫ value 0 = 𝟙 J := by
    dsimp only [h]
    rw [Category.assoc, ← Category.assoc _ (arrowEndpoint V 1),
       c.projected_finish]
    exact varying_faces.2
  refine ⟨c, hc, fiberwise p hp e c input output, h, ?_, h₀, h₁, ?_⟩
  · simp only [points, comparison_fst, witness, pullback.lift_fst_assoc]
    rfl
  · intro he
    have e' : SSet.const (X := J) coherentIso.x₀ = 𝟙 J := by
      rw [← h₀, ← Category.assoc, he, Category.assoc, h₁]
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app e' (op ⦋0⦌)) coherentIso.x₁
    change coherentIso.x₀ = coherentIso.x₁ at eq
    exact Bool.false_ne_true (congrArg (fun v : J _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) eq)

#print axioms exists_choice
#print axioms Choice.projected_start
#print axioms Choice.projected_finish
#print axioms Choice.total_path
#print axioms Choice.total_source
#print axioms Choice.total_over
#print axioms Choice.total_ends
#print axioms Choice.total_inverse
#print axioms fiberwise
#print axioms comparison_fst
#print axioms comparison_snd
#print axioms moving

end
end LeanFormalizations.Quasicategories.CovariantUniqueness.Regression
