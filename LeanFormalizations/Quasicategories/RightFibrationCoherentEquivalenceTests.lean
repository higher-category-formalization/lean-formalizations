module

import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredDiagrams
import LeanFormalizations.Quasicategories.RightAnodyneInterval
import LeanFormalizations.Quasicategories.RightFibrationCoherentEquivalence

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

open RightFibrationCategory

private abbrev B := (Δ[1] : SSet.{0})
private abbrev J := coherentIso.{0}

private def productFibration : RightFibrationCategory B :=
  ⟨Over.mk (fst B J), by
    rintro _ _ _ @⟨n, i, hi⟩
    exact coherentIso.rlp_cylinder_fst B _ (monomorphisms.infer_property _)⟩

private def identityFibration : RightFibrationCategory B :=
  ⟨Over.mk (𝟙 B), rightFibrations.id_mem B⟩

private def projection : productFibration ⟶ identityFibration :=
  ⟨Over.homMk (fst B J) (Category.comp_id _)⟩

-- The total comparison is genuinely noninvertible as a simplicial map.
private theorem not_mono_projection : ¬ Mono projection.hom.left := by
  intro h
  have eq : lift (𝟙 B) (SSet.const coherentIso.x₀) =
      lift (𝟙 B) (SSet.const coherentIso.x₁) :=
    (cancel_mono projection.hom.left).1 (by
      change _ ≫ fst B J = _ ≫ fst B J
      simp)
  have ev := ConcreteCategory.congr_hom (NatTrans.congr_app eq (Opposite.op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
  have hv : coherentIso.x₀ = coherentIso.x₁ :=
    congrArg (Prod.snd : B _⦋0⦌ × J _⦋0⦌ → J _⦋0⦌) ev
  exact Bool.false_ne_true (congrArg (fun v : J _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) hv)

example : pointwiseEquivalences B projection ∧ HasCoherentInverseOver projection ∧
    ¬ Mono projection.hom.left := by
  let : B.Quasicategory := (isKappaFiltered_stdSimplexOne.{0, 0} Cardinal.isRegular_aleph0).quasicategory
  have he : categoricalEquivalences projection.hom.left :=
    categoricalEquivalence_of_rlp_monomorphisms (coherentIso.rlp_cylinder_fst B)
  have hf := (pointwiseEquivalences_iff_categoricalEquivalences projection).2 he
  exact ⟨hf, (pointwiseEquivalences_iff_hasCoherentInverseOver projection).1 hf, not_mono_projection⟩

-- The braiding identifies both endpoint equations and the base equation
-- with the source's left-cylinder convention.
example {S : SSet.{0}} {X Y : Over S} {f g : X ⟶ Y}
    (h : SectionEnrichedSlice.CoherentlyHomotopicOver f g) :
    ∃ H : RightAnodyneInterval.cylinder.obj X.left ⟶ Y.left,
      (RightAnodyneInterval.endpoint false).app X.left ≫ H = f.left ∧
      (RightAnodyneInterval.endpoint true).app X.left ≫ H = g.left ∧
      H ≫ Y.hom = RightAnodyneInterval.projection.app X.left ≫ X.hom := by
  obtain ⟨H, h₀, h₁, hS⟩ := h
  have endpt (b : Bool) :
      (RightAnodyneInterval.endpoint b).app X.left ≫ (β_ J X.left).hom =
        lift (𝟙 X.left) (SSet.const (if b then coherentIso.x₁ else coherentIso.x₀)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [RightAnodyneInterval.endpoint]
  refine ⟨(β_ J X.left).hom ≫ H, ?_, ?_, ?_⟩
  · rw [← Category.assoc, endpt]
    exact h₀
  · rw [← Category.assoc, endpt]
    exact h₁
  · rw [Category.assoc, hS, ← Category.assoc]
    simp [RightAnodyneInterval.projection]

end LeanFormalizations.Quasicategories
