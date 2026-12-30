module

import LeanFormalizations.Quasicategories.CovariantPathSubstitution
import LeanFormalizations.Quasicategories.CoherentCylinder

/-!
# Substitution along a directed, non-Kan parameter

Vary the input by the nonconstant forward edge of the walking isomorphism.
Use an actual pullback of the entire section family. In particular the path
term, its contraction, and its comparison are never chosen on the new base.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty
  Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.CovariantPathSubstitutionTests
open CovariantPathSubstitution SimplicialMappingPath

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev J := coherentIso.{0}
private abbrev π := fst I J
private abbrev f := 𝟙 I
private abbrev q := sourceEval π f
private abbrev r := first π f
private abbrev src := stdSimplex.δ (1 : Fin 2) ≫ f
private abbrev U := pullback π src
private abbrev e : I ⟶ J := yonedaEquiv.symm coherentIso.hom.edge
private abbrev out : U ⟶ J := pullback.fst π src ≫ snd I J

private theorem hp : leftFibrations π := by
  rintro _ _ _ ⟨i, _⟩
  exact coherentIso.rlp_cylinder_fst I _ inferInstance

private abbrev t : I ⟶ (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀.from I

/-- The label at each time of the base context is that time on the walking isomorphism. -/
private def varying : I ⟶ U :=
  pullback.lift (CartesianMonoidalCategory.lift (t ≫ src) e) t (lift_fst ..)

private theorem direction : stdSimplex.δ 1 ≫ varying ≠ stdSimplex.δ 0 ≫ varying := by
  intro h
  have d := congrArg (· ≫ out) h
  have he : varying ≫ out = e := by rw [varying, out, pullback.lift_fst_assoc, lift_snd]
  rw [Category.assoc, Category.assoc, he, e, stdSimplex.δ_comp_yonedaEquiv_symm,
    stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, coherentIso.hom.tgt_eq] at d
  exact Bool.false_ne_true (congrArg
    (fun g : Δ[0] ⟶ J ↦ WalkingIso.equivBool
      ((yonedaEquiv g).obj 0)) d)

private abbrev π₁ := pullback.fst q varying
private abbrev π₂ := pullback.snd q varying

-- The proof applies to arbitrary chosen covariance and elimination data.
example : ∃ (c : Choice q) (a : Action q r) (C : Comparison a),
    IsPullback (restrict π₁ varying (pullback.condition (f := q) (g := varying)))
      (input π₂) (input q) varying ∧
    transport (c.subst (IsPullback.of_hasPullback q varying)) (π₁ ≫ r) =
      varying ≫ transport c r ∧
    uniqueness (c.subst (IsPullback.of_hasPullback q varying))
      (a.subst (pullback.condition (f := q) (g := varying))) = π₁ ≫ uniqueness c a ∧
    square (c.subst (IsPullback.of_hasPullback q varying))
      (C.subst (pullback.condition (f := q) (g := varying))) = π₁ ≫ square c C ∧
    stdSimplex.δ 1 ≫ (c.subst (IsPullback.of_hasPullback q varying)).center ≫ π₁ ≫ q ≠
      stdSimplex.δ 0 ≫ (c.subst (IsPullback.of_hasPullback q varying)).center ≫ π₁ ≫ q := by
  obtain ⟨⟨c⟩, ⟨a⟩, h⟩ := covariant_uniqueness π f hp
  obtain ⟨C⟩ := h a
  let sq := IsPullback.of_hasPullback q varying
  obtain ⟨ht, hu⟩ := uniqueness_substitution c a sq
  refine ⟨c, a, C, vertical_substitution sq, ht, hu, square_substitution c C sq, ?_⟩
  rw [show π₁ ≫ q = π₂ ≫ varying from pullback.condition,
    ← Category.assoc (c.subst sq).center, (c.subst sq).sec, Category.id_comp]
  exact direction

-- The boundary and the computation rule also hold for the reindexed term.
example (c : Choice q) (a : Action q r) (C : Comparison a) :
    let s := IsPullback.of_hasPullback q varying
    let K := square (c.subst s) (C.subst s.w)
    K ≫ arrowEndpoint _ 0 = π₁ ≫ uniqueness c a ∧
    K ≫ (ihom Δ[1]).map (arrowEndpoints _) =
      CartesianMonoidalCategory.lift (π₂ ≫ varying ≫ transport c r) (π₁ ≫ r) ≫ constantPath _ ∧
    ∀ {T : SSet.{0}} (x y : T ⟶ pullback q varying),
      x ≫ (c.subst s).contraction = y ≫ refl π₂ →
      x ≫ K = y ≫ π₁ ≫ r ≫ constantPath _ ≫ constantPath _ := by
  intro s K
  obtain ⟨h₀, _, hB, hR⟩ := square_relative (c.subst s) (C.subst s.w)
  obtain ⟨ht, hu⟩ := uniqueness_substitution c a s
  refine ⟨h₀.trans hu, ?_, ?_⟩
  · rw [← ht]; exact hB
  · intro T x y h
    exact (hR x y h).trans (by rw [Category.assoc π₁])

end
end LeanFormalizations.Quasicategories.CovariantPathSubstitutionTests
