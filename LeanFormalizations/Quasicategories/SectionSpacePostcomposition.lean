module

public import LeanFormalizations.Quasicategories.EdgeTransport

/-!
# Maps of section spaces over a fixed base

A map over the common base of two simplicial maps induces actual maps of
strict vertex pullbacks and fixed-diagram section spaces. On uncurried
families the second map is postcomposition. Both endpoint evaluations
commute with the resulting maps of strict fibers.

[HTT transport construction](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L109-L134)
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- A map over the base induces the actual comparison of strict vertex fibers. -/
@[expose]
noncomputable def vertexFiberMap {X X' Y : SSet.{u}} (p : X ⟶ Y) (q : X' ⟶ Y)
    (f : X ⟶ X') (hf : f ≫ q = p) (v : (Δ[0] : SSet.{u}) ⟶ Y) :
    pullback p v ⟶ pullback q v :=
  pullback.lift (pullback.fst p v ≫ f) (pullback.snd p v)
    (by rw [Category.assoc, hf, pullback.condition])

/-- The identity map over the base acts as the identity on the strict fiber. -/
@[simp]
theorem vertexFiberMap_id {X Y : SSet.{u}} (p : X ⟶ Y) (v : (Δ[0] : SSet.{u}) ⟶ Y) :
    vertexFiberMap p p (𝟙 X) (Category.id_comp p) v = 𝟙 (pullback p v) := by
  apply pullback.hom_ext <;> simp [vertexFiberMap]

/-- Composition of maps over the base is preserved by the induced fiber comparisons. -/
theorem vertexFiberMap_comp {X X' X'' Y : SSet.{u}}
    (p : X ⟶ Y) (q : X' ⟶ Y) (r : X'' ⟶ Y)
    (f : X ⟶ X') (g : X' ⟶ X'') (hf : f ≫ q = p) (hg : g ≫ r = q)
    (v : (Δ[0] : SSet.{u}) ⟶ Y) :
    vertexFiberMap p q f hf v ≫ vertexFiberMap q r g hg v =
      vertexFiberMap p r (f ≫ g) (by rw [Category.assoc, hg, hf]) v := by
  apply pullback.hom_ext <;> simp [vertexFiberMap, Category.assoc]

/-- The map of strict vertex fibers commutes with changing an equal point. -/
theorem vertexFiberMap_rebase {X X' Y : SSet.{u}} (p : X ⟶ Y) (q : X' ⟶ Y)
    (f : X ⟶ X') (hf : f ≫ q = p) {v w : (Δ[0] : SSet.{u}) ⟶ Y} (h : v = w) :
    vertexFiberMap p q f hf v ≫ eqToHom (congrArg (fun a : Δ[0] ⟶ Y ↦ pullback q a) h) =
      eqToHom (congrArg (fun a : Δ[0] ⟶ Y ↦ pullback p a) h) ≫ vertexFiberMap p q f hf w := by
  subst w
  simp

/-- A map over the base induces postcomposition on sections over a fixed diagram. -/
@[expose]
noncomputable def sectionSpacePostcompose {B X X' Y : SSet.{u}} (p : X ⟶ Y) (q : X' ⟶ Y)
    (f : X ⟶ X') (hf : f ≫ q = p) (g : B ⟶ Y) : sectionSpace p g ⟶ sectionSpace q g :=
  pullback.lift (pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint g) ≫ (ihom B).map f)
    (pullback.snd ((ihom B).map p) (functionSpaceDiagramPoint g))
    (by rw [Category.assoc, ← Functor.map_comp, hf, pullback.condition])

/-- The actual family of a section after postcomposition is the original
uncurried family composed with the map over the base. -/
theorem sectionSpaceHomEquiv_comp_postcompose {B X X' Y K : SSet.{u}}
    (p : X ⟶ Y) (q : X' ⟶ Y) (f : X ⟶ X') (hf : f ≫ q = p) (g : B ⟶ Y)
    (h : K ⟶ sectionSpace p g) :
    (sectionSpaceHomEquiv q g K (h ≫ sectionSpacePostcompose p q f hf g)).val =
      (sectionSpaceHomEquiv p g K h).val ≫ f := by
  change uncurry ((h ≫ sectionSpacePostcompose p q f hf g) ≫ pullback.fst _ _) =
    uncurry (h ≫ pullback.fst _ _) ≫ f
  have hh : sectionSpacePostcompose p q f hf g ≫
      pullback.fst ((ihom B).map q) (functionSpaceDiagramPoint g) =
    pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint g) ≫ (ihom B).map f :=
    pullback.lift_fst _ _ _
  rw [Category.assoc, hh, ← Category.assoc, uncurry_natural_right]

/-- Point evaluation commutes with the maps of sections and vertex fibers induced by
a given map over the common base. -/
theorem sectionSpacePostcompose_pointSectionEvaluation {B X X' Y : SSet.{u}}
    (p : X ⟶ Y) (q : X' ⟶ Y) (f : X ⟶ X') (hf : f ≫ q = p) (g : B ⟶ Y)
    (i : (Δ[0] : SSet.{u}) ⟶ B) :
    sectionSpacePostcompose p q f hf g ≫ pointSectionEvaluation q g i =
      pointSectionEvaluation p g i ≫ vertexFiberMap p q f hf (i ≫ g) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pointSectionEvaluation_fst_eq_family]
    have h : vertexFiberMap p q f hf (i ≫ g) ≫
        pullback.fst q (i ≫ g) = pullback.fst p (i ≫ g) ≫ f :=
      pullback.lift_fst _ _ _
    rw [Category.assoc, h, ← Category.assoc (pointSectionEvaluation p g i)]
    have hi := pointSectionEvaluation_fst_eq_family p g i (𝟙 (sectionSpace p g))
    rw [Category.id_comp] at hi
    have hpost := sectionSpaceHomEquiv_comp_postcompose p q f hf g (𝟙 (sectionSpace p g))
    rw [Category.id_comp] at hpost
    rw [hi, hpost]
    simp only [Category.assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Edge evaluation commutes with the maps of sections and vertex fibers induced by
a given map over the common base. -/
theorem sectionSpacePostcompose_edgeSectionEvaluation {X X' Y : SSet.{u}}
    (p : X ⟶ Y) (q : X' ⟶ Y) (f : X ⟶ X') (hf : f ≫ q = p) (g : Δ[1] ⟶ Y) (i : Fin 2) :
    sectionSpacePostcompose p q f hf g ≫ edgeSectionEvaluation q g i =
      edgeSectionEvaluation p g i ≫ vertexFiberMap p q f hf (stdSimplex.δ i ≫ g) :=
  sectionSpacePostcompose_pointSectionEvaluation p q f hf g (stdSimplex.δ i)

end LeanFormalizations.Quasicategories
