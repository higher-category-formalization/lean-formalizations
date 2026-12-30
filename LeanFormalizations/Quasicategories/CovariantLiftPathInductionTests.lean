module

import LeanFormalizations.Quasicategories.CovariantLiftPathInduction
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EdgeTransport

/-!
# A lift family with freely varying target

Over the walking arrow, use a cylinder with fiber the walking isomorphism.
Restrict its contraction to the forward edge in the time coordinate. This
gives a family with fixed input and identity label at the output.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty
  Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.LiftPathInductionTests
open LiftPathInduction SimplicialMappingPath

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev J := coherentIso.{0}
private abbrev π := fst I J
private abbrev b := 𝟙 I
private abbrev v (i : Fin 2) := stdSimplex.δ.{0} i ≫ b
private abbrev a : Δ[0] ⟶ Value π b 1 :=
  pullback.lift (lift (v 1) (SSet.const coherentIso.x₀)) (𝟙 _)
    (by rw [lift_fst, Category.id_comp])

private theorem hπ : leftFibrations π := by
  rintro _ _ _ ⟨i, _⟩
  exact coherentIso.rlp_cylinder_fst I _ inferInstance

private def edge : I ⟶ J := yonedaEquiv.symm coherentIso.hom.edge

private def slide : I ⊗ J ⟶ J :=
  (β_ I J).hom ≫ J ◁ edge ≫ coherentIso.sourceContraction

private def sections : J ⟶ sectionSpace π b :=
  (sectionSpaceHomEquiv π b J).symm ⟨lift (fst I J ≫ b) slide, lift_fst _ _⟩

private theorem at_vertex (i : Fin 2) :
    sections ≫ edgeSectionEvaluation π b i ≫ pullback.fst π (v i) =
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 J) ≫ stdSimplex.δ i ▷ J ≫
      lift (fst I J ≫ b) slide := by
  rw [edgeSectionEvaluation_fst_eq_family, sections, Equiv.apply_symm_apply]

private theorem endpoints (i : Fin 2) :
    sections ≫ edgeSectionEvaluation π b i ≫ pullback.fst π (v i) ≫ snd I J =
      if i = 0 then 𝟙 J else SSet.const coherentIso.x₀ := by
  rw [← Category.assoc (edgeSectionEvaluation _ _ _), ← Category.assoc sections,
    at_vertex, Category.assoc, Category.assoc, lift_snd, slide]
  have h (z : J _⦋0⦌) (he : stdSimplex.δ i ≫ edge = SSet.const z) :
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 J) ≫ stdSimplex.δ i ▷ J) ≫
        (β_ I J).hom ≫ J ◁ edge = lift (𝟙 J) (SSet.const z) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, whiskerLeft_snd, braiding_hom_snd_assoc, whiskerRight_fst_assoc,
        lift_snd, he, SSet.comp_const]
  fin_cases i
  · have he : stdSimplex.δ 0 ≫ edge = SSet.const coherentIso.x₁ := by
      rw [edge, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq, yonedaEquiv_symm_zero]
    rw [← Category.assoc (β_ I J).hom, ← Category.assoc, ← Category.assoc,
      h _ he, coherentIso.sourceContraction_equations.2.1]
    rfl
  · have he : stdSimplex.δ 1 ≫ edge = SSet.const coherentIso.x₀ := by
      rw [edge, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, yonedaEquiv_symm_zero]
    rw [← Category.assoc (β_ I J).hom, ← Category.assoc, ← Category.assoc,
      h _ he, coherentIso.sourceContraction_equations.1, ite_eq_right (by decide)]

private def lifts : J ⟶ Lifts π b a := by
  refine pullback.lift sections (stdSimplex.isTerminalObj₀.from _) ?_
  apply pullback.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, a, pullback.lift_fst, lift_fst, ← pullback.condition,
        pullback.lift_snd] using congrArg (· ≫ v 1)
          (stdSimplex.isTerminalObj₀.hom_ext
            (sections ≫ edgeSectionEvaluation π b 1 ≫ pullback.snd π (v 1))
            (stdSimplex.isTerminalObj₀.from J))
    · simpa only [a, Category.assoc, pullback.lift_fst_assoc, lift_snd, SSet.comp_const,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using endpoints 1
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private abbrev label := pullback.fst π (v 0) ≫ snd I J

private theorem moving : lifts ≫ first π b a ≫ label = 𝟙 J := by
  rw [lifts, first, Category.assoc _ (edgeSectionEvaluation _ _ _), pullback.lift_fst_assoc]
  exact (endpoints 0).trans (ite_eq_left rfl)

example : Nonempty (Contraction π b a) ∧ Nonempty (Action (first π b a)) :=
  ⟨exists_contraction π b a hπ, lift_action π b a hπ⟩

-- The chosen transport always has a constant label. The uniqueness path
-- computed by induction has the whole parameter as its final label.
example (c : Contraction π b a) (d : Action (first π b a)) :
    lifts ≫ uniqueness c d ≫ arrowEndpoint _ 1 ≫ label = 𝟙 J ∧
    lifts ≫ uniqueness c d ≫ arrowEndpoint _ 0 ≫ label ≠ 𝟙 J := by
  have h := prescribed c d
  constructor
  · have k := congrArg (· ≫ snd _ _ ≫ label) h
    simp only [Category.assoc, arrowEndpoints, lift_snd_assoc] at k
    rw [k, moving]
  · have k := congrArg (· ≫ fst _ _ ≫ label) h
    simp only [Category.assoc, arrowEndpoints, lift_fst_assoc] at k
    rw [k]
    intro eq
    let x : Δ[0] ⟶ J := SSet.const coherentIso.x₀
    let y : Δ[0] ⟶ J := SSet.const coherentIso.x₁
    have he : x = y := by
      rw [← Category.comp_id x, ← Category.comp_id y, ← eq, ← Category.assoc x,
        ← Category.assoc y, ← Category.assoc (x ≫ lifts), ← Category.assoc (y ≫ lifts),
        Category.assoc x, Category.assoc y,
        stdSimplex.isTerminalObj₀.hom_ext (x ≫ lifts ≫ basePoint π b a)
          (y ≫ lifts ≫ basePoint π b a)]
    have vtx := ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    exact Bool.false_ne_true (congrArg (fun w : J _⦋0⦌ ↦ WalkingIso.equivBool (w.obj 0)) vtx)

-- Exercise the relative homotopy through a public import, including the
-- fixed-reflexivity restriction. No particular choice of action is used.
example (c : Contraction π b a) (d : Action (first π b a)) :
    ∃ G : J ⟶ paths (paths (Value π b 0)),
      G ≫ arrowEndpoint _ 0 = lifts ≫ uniqueness c d ∧
      G ≫ arrowEndpoint _ 1 = lifts ≫ projected c ∧
      G ≫ (ihom Δ[1]).map (arrowEndpoints _) =
        lifts ≫ uniqueness c d ≫ arrowEndpoints _ ≫ constantPath _ ∧
      ∀ (z : J ⟶ Lifts π b a), lifts ≫ c.shrink = z ≫ constantPath _ →
        G = z ≫ first π b a ≫ constantPath _ ≫ constantPath _ := by
  obtain ⟨H, h₀, h₁, hb, hr⟩ := uniqueness_relative c hπ d
  refine ⟨lifts ≫ H, by rw [Category.assoc, h₀], by rw [Category.assoc, h₁], ?_, hr lifts⟩
  rw [Category.assoc, hb, ← prescribed c d, Category.assoc (uniqueness c d)]

end
end LeanFormalizations.Quasicategories.LiftPathInductionTests
