import test.TerminalOuterTwoHorns
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Edge inverses over a terminal base

The inverse triangles from the degree-two case supply Mathlib's
`Edge.InvStruct`. For the right-fibration case, the already proved first
2-horn filler supplies a retraction of every edge, which gives inverses
in the homotopy category.
-/

namespace HCF.RelativeSectionRestriction

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonoidalClosed
open SSet (yonedaEquiv)
open SSet.stdSimplex (yonedaEquiv_δ_comp yonedaEquiv_σ_comp)
open scoped Simplicial

universe u

local notation "δ" => SSet.stdSimplex.δ
local notation "σ" => SSet.stdSimplex.σ

/-- Interpret the two-dimensional faces as an edge and a composition triangle. -/
private theorem edgeRetractionOfTriangle {X : SSet.{u}} {x y : X _⦋0⦌} (e : SSet.Edge x y)
    (L : (Δ[2] : SSet.{u}) ⟶ X)
    (h₂ : δ 2 ≫ L = yonedaEquiv.symm e.edge)
    (h₁ : δ 1 ≫ L = σ 0 ≫ δ 1 ≫ yonedaEquiv.symm e.edge) :
    ∃ r : SSet.Edge y x, r.edge = yonedaEquiv (δ 0 ≫ L) ∧
      Nonempty (SSet.Edge.CompStruct e r (.id x)) := by
  let g : (Δ[1] : SSet.{u}) ⟶ X := yonedaEquiv.symm e.edge
  have src : X.δ 1 (yonedaEquiv (δ 0 ≫ L)) = y := by
    rw [← yonedaEquiv_δ_comp]
    calc
      yonedaEquiv (δ 1 ≫ δ 0 ≫ L) = yonedaEquiv (δ 0 ≫ δ 2 ≫ L) :=
        congrArg yonedaEquiv (SSet.stdSimplex.δ_comp_δ_assoc (i := 0) (j := 1) (by decide) L).symm
      _ = y := by rw [h₂, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.tgt_eq]
  have tgt : X.δ 0 (yonedaEquiv (δ 0 ≫ L)) = x := by
    rw [← yonedaEquiv_δ_comp]
    calc
      yonedaEquiv (δ 0 ≫ δ 0 ≫ L) = yonedaEquiv (δ 0 ≫ δ 1 ≫ L) :=
        congrArg yonedaEquiv (SSet.stdSimplex.δ_comp_δ_assoc (i := 0) (j := 0) (by decide) L).symm
      _ = yonedaEquiv (δ 1 ≫ g) := by
        rw [h₁]
        exact congrArg yonedaEquiv (SSet.stdSimplex.δ_comp_σ_self_assoc (i := 0) (δ 1 ≫ g))
      _ = x := by rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.src_eq]
  let r := SSet.Edge.mk (yonedaEquiv (δ 0 ≫ L)) src tgt
  refine ⟨r, rfl, ⟨SSet.Edge.CompStruct.mk (yonedaEquiv L) ?_ ?_ ?_⟩⟩
  · rw [← yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply]
  · exact (yonedaEquiv_δ_comp L 0).symm
  · rw [← yonedaEquiv_δ_comp, h₁, yonedaEquiv_σ_comp, yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, e.src_eq, SSet.Edge.id_edge]

/-- The same inverse edge satisfies both composition triangles in Mathlib's data type. -/
theorem terminalLeftFibrationEdgeInvStruct {X D : SSet.{u}} (t : IsTerminal D)
    {p : X ⟶ D} (hp : LeftFibrationLifting p) {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    Nonempty e.InvStruct := by
  obtain ⟨L, R, hL₂, hL₁, hR₀, hR₁, hR₂⟩ :=
    terminalLeftFibrationInverseTriangles t hp (yonedaEquiv.symm e.edge)
  obtain ⟨r, hr, ⟨compL⟩⟩ := edgeRetractionOfTriangle e L hL₂ hL₁
  refine ⟨⟨r, compL, SSet.Edge.CompStruct.mk (yonedaEquiv R) ?_ ?_ ?_⟩⟩
  · rw [← yonedaEquiv_δ_comp, hR₂, hr]
  · rw [← yonedaEquiv_δ_comp, hR₀, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_δ_comp, hR₁, yonedaEquiv_σ_comp, yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, e.tgt_eq, SSet.Edge.id_edge]

theorem terminalLeftFibrationEdgeIsIso {X D : SSet.{u}} (t : IsTerminal D)
    {p : X ⟶ D} (hp : LeftFibrationLifting p) {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  obtain ⟨I⟩ := terminalLeftFibrationEdgeInvStruct t hp e
  exact ⟨⟨SSet.HomotopyCategory.homMk I.inv,
    by simpa using SSet.HomotopyCategory.homMk_comp_homMk I.homInvId,
    by simpa using SSet.HomotopyCategory.homMk_comp_homMk I.invHomId⟩⟩

private theorem terminalFirstTwoHornEdgeRetraction {X D : SSet.{u}} (t : IsTerminal D)
    {p : X ⟶ D} (h : HasLiftingProperty Λ[2, (0 : Fin 3)].ι p)
    {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    ∃ r : SSet.Edge y x, SSet.HomotopyCategory.homMk e ≫ SSet.HomotopyCategory.homMk r = 𝟙 _ := by
  let g : (Δ[1] : SSet.{u}) ⟶ X := yonedaEquiv.symm e.edge
  let f := SSet.horn₂₀.isPushout.desc g (σ 0 ≫ δ 1 ≫ g)
    (SSet.stdSimplex.δ_comp_σ_succ_assoc (i := 0) (δ 1 ≫ g)).symm
  have sq : CommSq f Λ[2, (0 : Fin 3)].ι p (t.from _) := ⟨t.hom_ext _ _⟩
  have h₂ : δ 2 ≫ sq.lift = g := by
    rw [← SSet.horn.ι_ι_assoc 0 2 (by decide), sq.fac_left]
    exact IsPushout.inl_desc ..
  have h₁ : δ 1 ≫ sq.lift = σ 0 ≫ δ 1 ≫ g := by
    rw [← SSet.horn.ι_ι_assoc 0 1 (by decide), sq.fac_left]
    exact IsPushout.inr_desc ..
  obtain ⟨r, _, ⟨comp⟩⟩ := edgeRetractionOfTriangle e sq.lift h₂ h₁
  exact ⟨r, by simpa using SSet.HomotopyCategory.homMk_comp_homMk comp⟩

theorem terminalRightFibrationEdgeIsIso {X D : SSet.{u}} (t : IsTerminal D)
    {p : X ⟶ D} (hp : RightFibrationLifting p) {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  let h := terminalRightFibrationLiftsFirstTwoHorn t p hp
  obtain ⟨r, hr⟩ := terminalFirstTwoHornEdgeRetraction t h e
  obtain ⟨s, hs⟩ := terminalFirstTwoHornEdgeRetraction t h r
  have he : SSet.HomotopyCategory.homMk e = SSet.HomotopyCategory.homMk s := by
    rw [← Category.comp_id (SSet.HomotopyCategory.homMk e), ← hs, ← Category.assoc,
      hr, Category.id_comp]
  exact ⟨⟨SSet.HomotopyCategory.homMk r, hr, he ▸ hs⟩⟩

theorem terminalOneSidedHomotopyMorphismIsIso {X D : SSet.{u}} (t : IsTerminal D)
    {p : X ⟶ D} (hp : LeftFibrationLifting p ∨ RightFibrationLifting p)
    {x y : X.HomotopyCategory} (f : x ⟶ y) : IsIso f := by
  induction f using SSet.HomotopyCategory.hom_rec with
  | homMk e =>
      rcases hp with h | h
      · exact terminalLeftFibrationEdgeIsIso t h e
      · exact terminalRightFibrationEdgeIsIso t h e
  | comp f g hf hg => infer_instance

theorem terminalOneSidedQuasicategory {X D : SSet.{u}} (t : IsTerminal D) {p : X ⟶ D}
    (hp : LeftFibrationLifting p ∨ RightFibrationLifting p) : SSet.Quasicategory X := by
  apply (SSet.quasicategory_iff_of_isTerminal p t).2
  constructor
  rintro _ _ _ ⟨i, h₀, hₙ⟩
  rcases hp with h | h
  · exact h _ _ hₙ
  · exact h _ _ h₀

/-- The same hypothesis on a map over an arbitrary base gives the two
hypotheses for the homotopy-category step on its relative section space. -/
theorem relativeSectionsOneSidedQuasicategoryAndHomotopyIsos {A D E : SSet.{u}} (p : E ⟶ D)
    (hp : LeftFibrationLifting p ∨ RightFibrationLifting p) (a : A ⟶ D) :
    SSet.Quasicategory (relativeSections p a) ∧
      ∀ {x y : (relativeSections p a).HomotopyCategory} (f : x ⟶ y), IsIso f := by
  have h : LeftFibrationLifting (pullback.snd ((ihom A).map p) (mapVertex a)) ∨
      RightFibrationLifting (pullback.snd ((ihom A).map p) (mapVertex a)) :=
    hp.imp (fun h => leftFibrationRelativeSections p h a) (fun h => rightFibrationRelativeSections p h a)
  exact ⟨terminalOneSidedQuasicategory CartesianMonoidalCategory.isTerminalTensorUnit h,
    fun f => terminalOneSidedHomotopyMorphismIsIso CartesianMonoidalCategory.isTerminalTensorUnit h f⟩

#print axioms terminalLeftFibrationEdgeInvStruct
#print axioms terminalLeftFibrationEdgeIsIso
#print axioms terminalRightFibrationEdgeIsIso
#print axioms terminalOneSidedHomotopyMorphismIsIso
#print axioms terminalOneSidedQuasicategory
#print axioms relativeSectionsOneSidedQuasicategoryAndHomotopyIsos

end HCF.RelativeSectionRestriction
