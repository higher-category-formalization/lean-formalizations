module

public import LeanFormalizations.Quasicategories.CartesianFixedBaseTriangle
public import LeanFormalizations.Quasicategories.CartesianCoherentSlicePath
public import LeanFormalizations.Quasicategories.RightFibrationCartesianCriterion
public import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# The Cartesian Kan-fiber criterion

A Cartesian fibration over an arbitrary simplicial base is a right
fibration when its strict vertex fibers are Kan. A factoring triangle
connects an arbitrary edge to a Cartesian lift in the same strict
slice fiber. That fiber is Kan, so the edge extends to a coherent path
and the Cartesian mark transfers. Right fibrations supply both
Cartesian lifting and Kan vertex fibers.

This proves the remaining equivalence in HTT Proposition 2.4.2.4.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

/-- A Cartesian fibration over an arbitrary simplicial base with Kan strict
vertex fibers is a right fibration. -/
theorem rightFibrations_of_cartesianFibrations_of_kanFibers {X Y : SSet.{u}}
    (q : X ⟶ Y) (hq : cartesianFibrations q)
    (hKan : ∀ y : (Δ[0] : SSet.{u}) ⟶ Y, (pullback q y).KanComplex) :
    rightFibrations q := by
  refine (rightFibrations_iff_cartesianFibrations_and_all_edges q).2 ⟨hq, fun e ↦ ?_⟩
  let : InnerFibration q := (innerFibration_iff q).2 hq.1
  obtain ⟨c, t, hc, ht₀, ht₁, htq⟩ := cartesianFibrations_factors_edge q hq e
  let P := (Δ[0] : SSet.{u})
  let p := simplicialJoinInr Δ[1] P ≫ (simplicialJoinStdIso 1 0).hom ≫ t
  let h := leftJoinExtensionsPostcomp p q
  have htq' : t ≫ q = stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ t ≫ q := by
    rw [← Category.assoc (stdSimplex.δ (1 : Fin 3)), ht₁]
    exact htq
  obtain ⟨a, ha, hab⟩ := exists_edgeInOvercategory_of_fixedBaseTriangle q t htq'
  let s := stdSimplex.δ (1 : Fin 2) ≫ a ≫ h
  let C := pullback h s
  let ep := stdSimplex.σ.{u} (0 : Fin 1)
  let g : (Δ[1] : SSet.{u}) ⟶ C := pullback.lift a ep hab
  let : (pullback q (s ≫ leftJoinExtensionsProjection (p ≫ q))).KanComplex := hKan _
  let : C.KanComplex := kanComplex_leftJoinExtensionsRelativeFiber p q s
  let f := SSet.yonedaEquiv.symm coherentIso.hom.{u}.edge
  have hf : HasLiftingProperty f (terminal.from C) :=
    anodyneExtensions_coherentIso_forwardEdge _ (by
      rw [← HomotopicalAlgebra.fibration_iff]
      infer_instance)
  let sq : CommSq g f (terminal.from C) (terminal.from coherentIso.{u}) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := (hf.sq_hasLift sq).exists_lift
  let v := l.l ≫ pullback.fst h s
  have hfa : f ≫ v = a := by
    rw [← Category.assoc, l.fac_left, pullback.lift_fst]
  have left : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const coherentIso.x₀ := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]
  have right : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const coherentIso.x₁ := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]
  have hleft : v.app (op ⦋0⦌) coherentIso.x₀ = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ a) := by
    have eq := congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) hfa
    rw [← Category.assoc, left, SSet.const_comp] at eq
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv eq
  have hright : v.app (op ⦋0⦌) coherentIso.x₁ = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ a) := by
    have eq := congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) hfa
    rw [← Category.assoc, right, SSet.const_comp] at eq
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv eq
  have hmark := isCartesianEdge_iff_coherentPath_in_strictSliceFiber p q s l.l
  dsimp only at hmark
  change IsCartesianEdge q ((simplicialJoinStdIso 0 0).inv ≫
      overcategoryConeDiagram p (v.app (op ⦋0⦌) coherentIso.x₀)) ↔
    IsCartesianEdge q ((simplicialJoinStdIso 0 0).inv ≫
      overcategoryConeDiagram p (v.app (op ⦋0⦌) coherentIso.x₁)) at hmark
  have he : (simplicialJoinStdIso 0 0).inv ≫
      overcategoryConeDiagram p (v.app (op ⦋0⦌) coherentIso.x₀) = e := by
    rw [hleft, ha]
    exact ht₁
  have hc' : (simplicialJoinStdIso 0 0).inv ≫
      overcategoryConeDiagram p (v.app (op ⦋0⦌) coherentIso.x₁) = c := by
    rw [hright, ha]
    exact ht₀
  rw [he, hc'] at hmark
  exact hmark.mpr hc

/-- A map of simplicial sets is a right fibration exactly when it is
Cartesian and its actual strict vertex fibers are Kan complexes. -/
theorem rightFibrations_iff_cartesianFibrations_and_kanFibers {X Y : SSet.{u}} (q : X ⟶ Y) :
    rightFibrations q ↔ cartesianFibrations q ∧
      ∀ y : (Δ[0] : SSet.{u}) ⟶ Y, (pullback q y).KanComplex := by
  constructor
  · intro h
    let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
    exact ⟨cartesianFibrations_of_rightFibrations q h, kanComplex_pullback_of_rightFibrations q h⟩
  · rintro ⟨hq, hKan⟩
    exact rightFibrations_of_cartesianFibrations_of_kanFibers q hq hKan

end LeanFormalizations.Quasicategories
