module

import LeanFormalizations.Quasicategories.RightAnodyneOverTarget
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

private abbrev A : SSet.{0} := Λ[2, 1]
private abbrev B : SSet.{0} := Δ[2]
private abbrev Y : SSet.{0} := Δ[3]
private abbrev i : A ⟶ B := (Λ[2, 1] : B.Subcomplex).ι

/-- The actual initial 2-face of a larger simplex, not an identity on the base. -/
private abbrev f : B ⟶ Y := stdSimplex.δ (3 : Fin 4)

private noncomputable abbrev X : SSet.{0} :=
  pullback (terminal.from coherentIso.{0}) (terminal.from Y)

private noncomputable abbrev p : X ⟶ Y :=
  pullback.snd (terminal.from coherentIso.{0}) (terminal.from Y)

private theorem p_rightFibration : rightFibrations p := by
  have hJ : rightFibrations (terminal.from coherentIso.{0}) := by
    rintro _ _ _ ⟨j, _⟩
    exact coherentIso.rlp_terminal_from _ (monomorphisms.infer_property _)
  exact rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hJ

/-- Supply different coherent-interval labels at the middle and outer vertices of the horn. -/
private def label : A ⟶ coherentIso.{0} :=
  (coherentIso.homEquivVertices A).symm fun v =>
    if stdSimplex.obj₀Equiv v.val = (1 : Fin 3) then WalkingIso.one else WalkingIso.zero

private noncomputable def a : A ⟶ X :=
  pullback.lift label (i ≫ f) (terminal.hom_ext _ _)

private theorem sq : CommSq a i p f :=
  ⟨pullback.lift_snd _ _ _⟩

/-- Establish the target-only property directly using a right-horn instance,
not the forward implication being tested in the original file. -/
private theorem strictExtension :
    ∀ ⦃T : SSet.{0}⦄ (q : T ⟶ B), rightFibrations q →
      ∀ (s : A ⟶ T), s ≫ q = i → ∃ t : B ⟶ T, i ≫ t = s ∧ t ≫ q = 𝟙 B := by
  intro T q hq s hs
  have h : HasLiftingProperty i q := hq i (rightHornInclusions.intro 1 (by decide))
  let sq' : CommSq s i q (𝟙 B) := ⟨by simpa only [Category.comp_id] using hs⟩
  obtain ⟨l⟩ := (h.sq_hasLift sq').exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩

/-- Apply the reverse implication to an actual lifting problem whose bottom
edge is a proper face and whose right-hand projection has nontrivial fiber. -/
example : ∃ l : B ⟶ X, i ≫ l = a ∧ l ≫ p = f := by
  have h : rightAnodyneExtensions i :=
    (rightAnodyneExtensions_iff_strictExtensionOverTarget i).2 strictExtension
  obtain ⟨l⟩ := ((h p p_rightFibration).sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩

end LeanFormalizations.Quasicategories
