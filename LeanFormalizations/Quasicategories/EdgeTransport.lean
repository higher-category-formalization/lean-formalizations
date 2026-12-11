module

public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
public import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Transport along an edge of a left fibration

Evaluation of an actual section family agrees with restricting its uncurried
map to the endpoint. A section of source evaluation gives transport to the
target vertex fiber. Any two choices give coherently homotopic maps.

[HTT Proposition 2.1.3.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L427-L500)
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty
open CartesianMonoidalCategory (lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private theorem comp_pointCotensorNatIso_hom_app {K X : SSet.{u}}
    (f : K ⟶ (ihom (Δ[0] : SSet.{u})).obj X) :
    f ≫ pointCotensorNatIso.hom.app X =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ uncurry f := by
  rw [pointCotensorNatIso_hom_app, uncurry_eq, ← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ (ihom.ev Δ[0]).app X)
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd, Category.comp_id]
    rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]

/-- Changing the label of an equal point preserves the first strict pullback projection. -/
theorem pullback_fst_after_point_cast {X Y : SSet.{u}} (p : X ⟶ Y)
    {v w : (Δ[0] : SSet.{u}) ⟶ Y} (e : v = w) :
    eqToHom (congrArg (fun i : (Δ[0] : SSet.{u}) ⟶ Y ↦ pullback p i) e) ≫
      pullback.fst p w = pullback.fst p v := by
  subst w
  simp

/-- On a family of lifts, point evaluation restricts the family to that point. -/
theorem pointSectionEvaluation_fst_eq_family {B X Y K : SSet.{u}} (p : X ⟶ Y)
    (g : B ⟶ Y) (i : (Δ[0] : SSet.{u}) ⟶ B) (h : K ⟶ sectionSpace p g) :
    h ≫ pointSectionEvaluation p g i ≫ pullback.fst p (i ≫ g) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
        i ▷ K ≫ (sectionSpaceHomEquiv p g K h).val := by
  let f := h ≫ pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint g)
  have hr : sectionSpaceRestriction i p g ≫
      pullback.fst ((ihom (Δ[0] : SSet.{u})).map p) (functionSpaceDiagramPoint (i ≫ g)) =
    pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint g) ≫ (pre i).app X :=
    pullback.lift_fst _ _ _
  have hc : h ≫ pointSectionEvaluation p g i ≫ pullback.fst p (i ≫ g) =
      (f ≫ (pre i).app X) ≫ pointCotensorNatIso.hom.app X := by
    simp only [pointSectionEvaluation, Category.assoc, pointSectionSpaceIso_hom_fst, f]
    rw [← Category.assoc (sectionSpaceRestriction i p g), hr]
    rfl
  rw [hc, comp_pointCotensorNatIso_hom_app, uncurry_pre_app]
  rfl

/-- On a family of lifts, evaluation is restriction of the family to the specified endpoint. -/
theorem edgeSectionEvaluation_fst_eq_family {X Y K : SSet.{u}} (p : X ⟶ Y)
    (g : Δ[1] ⟶ Y) (i : Fin 2) (h : K ⟶ sectionSpace p g) :
    h ≫ edgeSectionEvaluation p g i ≫ pullback.fst p (stdSimplex.δ i ≫ g) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
        stdSimplex.δ i ▷ K ≫ (sectionSpaceHomEquiv p g K h).val :=
  pointSectionEvaluation_fst_eq_family p g (stdSimplex.δ i) h

/-- A section of source evaluation chooses a lift of the edge for every
point of the source vertex fiber. -/
theorem exists_section_edgeSectionEvaluation_source {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) (g : Δ[1] ⟶ Y) :
    ∃ s : pullback p (stdSimplex.δ (1 : Fin 2) ≫ g) ⟶ sectionSpace p g,
      s ≫ edgeSectionEvaluation p g 1 = 𝟙 _ := by
  obtain ⟨s, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms
    (rlp_monomorphisms_edgeSectionEvaluation_source p hp g)
  exact ⟨s, hs⟩

/-- The transport maps obtained from any two choices of section are
coherently homotopic as maps between the actual vertex fibers. -/
theorem exists_edgeTransport_coherentHomotopy_of_sections {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) (g : Δ[1] ⟶ Y)
    {s t : pullback p (stdSimplex.δ (1 : Fin 2) ≫ g) ⟶ sectionSpace p g}
    (hs : s ≫ edgeSectionEvaluation p g 1 = 𝟙 _)
    (ht : t ≫ edgeSectionEvaluation p g 1 = 𝟙 _) :
    ∃ H : pullback p (stdSimplex.δ (1 : Fin 2) ≫ g) ⊗ coherentIso.{u} ⟶
        pullback p (stdSimplex.δ (0 : Fin 2) ≫ g),
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = s ≫ edgeSectionEvaluation p g 0 ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = t ≫ edgeSectionEvaluation p g 0 := by
  obtain ⟨H, h₀, h₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms
    (rlp_monomorphisms_edgeSectionEvaluation_source p hp g) hs ht
  exact ⟨H ≫ edgeSectionEvaluation p g 0,
    by rw [← Category.assoc, h₀], by rw [← Category.assoc, h₁]⟩

end LeanFormalizations.Quasicategories
