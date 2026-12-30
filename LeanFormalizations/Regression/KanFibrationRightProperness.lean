import LeanFormalizations.Quasicategories.KanFibrationRightProperness
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.Cisinski3128

section Tests

/-- A nonidentity projection onto a raw standard 1-simplex; the point
    factor is terminal. The original base is not required to be Kan. -/
private noncomputable def pointProductIso (B : SSet.{u}) :
    ((Δ[0] : SSet.{u}) ⨯ B) ≅ B where
  hom := prod.snd
  inv := prod.lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B)
  hom_inv_id := by
    apply prod.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  inv_hom_id := by simp

private theorem pointProduct_fibration (B : SSet.{u}) :
    Fibration (prod.snd : ((Δ[0] : SSet.{u}) ⨯ B) ⟶ B) := by
  let : IsIso (prod.snd : ((Δ[0] : SSet.{u}) ⨯ B) ⟶ B) :=
    inferInstanceAs (IsIso (pointProductIso B).hom)
  exact (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.of_isIso _ _)

/-- Distinct outer horn endpoints on the actual non-Kan standard interval:
    the base-change map is the total-space projection of the chosen square. -/
example :
    IsIso (toKanHomotopyCategory.map
      (pullback.snd (horn 1 (0 : Fin 2)).ι
        (prod.snd : ((Δ[0] : SSet.{u}) ⨯ (Δ[1] : SSet.{u})) ⟶ Δ[1]))) := by
  let p : ((Δ[0] : SSet.{u}) ⨯ (Δ[1] : SSet.{u})) ⟶ Δ[1] := prod.snd
  let : Fibration p := pointProduct_fibration _
  exact baseChange_weq_of_kanFibration (IsPullback.of_hasPullback (horn 1 (0 : Fin 2)).ι p)
    (isIso_toKanHomotopyCategory_map_of_anodyneExtensions (anodyneExtensions.horn_ι (0 : Fin 2)))

example :
    IsIso (toKanHomotopyCategory.map
      (pullback.snd (horn 1 (1 : Fin 2)).ι
        (prod.snd : ((Δ[0] : SSet.{u}) ⨯ (Δ[1] : SSet.{u})) ⟶ Δ[1]))) := by
  let p : ((Δ[0] : SSet.{u}) ⨯ (Δ[1] : SSet.{u})) ⟶ Δ[1] := prod.snd
  let : Fibration p := pointProduct_fibration _
  exact baseChange_weq_of_kanFibration (IsPullback.of_hasPullback (horn 1 (1 : Fin 2)).ι p)
    (isIso_toKanHomotopyCategory_map_of_anodyneExtensions (anodyneExtensions.horn_ι (1 : Fin 2)))

/-- The OTHER projection of the actual square, testing the second assertion
    on a trivial projection over the same raw interval. -/
example (k : Fin 2) :
    IsIso (toKanHomotopyCategory.map
      (pullback.fst (horn 1 k).ι
        (prod.snd : ((Δ[0] : SSet.{u}) ⨯ (Δ[1] : SSet.{u})) ⟶ Δ[1]))) := by
  let p : ((Δ[0] : SSet.{u}) ⨯ (Δ[1] : SSet.{u})) ⟶ Δ[1] := prod.snd
  let : Fibration p := pointProduct_fibration _
  let : IsIso p := inferInstanceAs (IsIso (pointProductIso (Δ[1] : SSet.{u})).hom)
  exact baseChange_trivial_kanFibration (IsPullback.of_hasPullback (horn 1 k).ι p)
    (by infer_instance)

private abbrev Colors : SSet.{0} := (SimplicialObject.const (Type 0)).obj (Fin 2)

private noncomputable abbrev colorProjection : Colors ⟶ ⊤_ SSet.{0} := terminal.from _

private noncomputable abbrev isoProjection : coherentIso.{0} ⟶ ⊤_ SSet.{0} :=
  terminal.from _

private theorem colorProjection_fibration : Fibration colorProjection := by
  let ht : IsTerminal (C := SSet.{0}) ((SimplicialObject.const (Type 0)).obj PUnit) :=
    Functor.isTerminalConst _ Types.isTerminalPUnit
  exact (isFibrant_iff_of_isTerminal (ht.from Colors) ht).2 (SSet.fibration_of_const _)

-- A boundary simplex omits one of the two vertices. Its color is
-- the remaining vertex, so choosing the first vertex is natural in the degree.
private def colorBoundary : (∂Δ[1] : SSet.{0}) ⟶ Colors where
  app _ := ↾fun s ↦ stdSimplex.asOrderHom s.val 0
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro s
    let x := stdSimplex.asOrderHom s.val
    change x (f.unop.toOrderHom 0) = x 0
    have hs : ¬ Function.Surjective x := s.property
    obtain ⟨j, hj⟩ := not_forall.mp hs
    have h₁ : x (f.unop.toOrderHom 0) ≠ j := fun h ↦ hj ⟨_, h⟩
    have h₂ : x 0 ≠ j := fun h ↦ hj ⟨_, h⟩
    omega

private theorem colorProjection_not_rlp : ¬ (monomorphisms SSet.{0}).rlp colorProjection := by
  intro hp
  let i := (boundary.{0} 1).ι
  let _ : HasLiftingProperty i colorProjection := hp _ (monomorphisms.infer_property _)
  have sq : CommSq colorBoundary i colorProjection (terminal.from (Δ[1] : SSet.{0})) :=
    ⟨terminal.hom_ext _ _⟩
  have same : stdSimplex.δ (1 : Fin 2) ≫ sq.lift = stdSimplex.δ (0 : Fin 2) ≫ sq.lift := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
    rfl
  have e (j : Fin 2) : boundary.ι j ≫ colorBoundary = stdSimplex.δ j ≫ sq.lift := calc
    _ = boundary.ι j ≫ (i ≫ sq.lift) := congrArg (boundary.ι j ≫ ·) sq.fac_left.symm
    _ = _ := by rw [← Category.assoc, boundary.ι_ι]
  have h := congrArg (fun c : (Δ[0] : SSet.{0}) ⟶ Colors ↦ SSet.yonedaEquiv c)
    ((e 1).trans (same.trans (e 0).symm))
  change (0 : Fin 2) = 1 at h
  exact (by decide : (0 : Fin 2) ≠ 1) h

private theorem colorProjection_not_weq :
    letI : ModelCategory SSet.{0} := KanQuillen.model
    ¬ weakEquivalences SSet.{0} colorProjection := by
  let _ : ModelCategory SSet.{0} := KanQuillen.model
  let _ : Fibration colorProjection := colorProjection_fibration
  intro hp
  exact colorProjection_not_rlp
    ((rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration colorProjection).2 hp)

private theorem isoProjection_trivial :
    letI : ModelCategory SSet.{0} := KanQuillen.model
    trivialFibrations SSet.{0} isoProjection := by
  let _ : ModelCategory SSet.{0} := KanQuillen.model
  rw [← cofibrations_rlp, KanQuillen.model_spec.1]
  exact coherentIso.rlp_terminal_from

-- With the horizontal collapse weak, test the first implication with a
-- right-hand Kan fibration whose two components stay distinct.
example :
    letI : ModelCategory SSet.{0} := KanQuillen.model
    weakEquivalences SSet.{0} (pullback.snd isoProjection colorProjection) ∧
      ¬ weakEquivalences SSet.{0} colorProjection := by
  let _ : ModelCategory SSet.{0} := KanQuillen.model
  have h := kanQuillen_rightProperness
    (IsPullback.of_hasPullback isoProjection colorProjection) colorProjection_fibration
  exact ⟨h.1 isoProjection_trivial.2, colorProjection_not_weq⟩

-- Switch the two collapses. The lower arrow now has the two-color
-- obstruction, and the pulled-back vertical arrow is weak.
example :
    letI : ModelCategory SSet.{0} := KanQuillen.model
    weakEquivalences SSet.{0} (pullback.fst colorProjection isoProjection) ∧
      ¬ weakEquivalences SSet.{0} colorProjection := by
  let _ : ModelCategory SSet.{0} := KanQuillen.model
  have h := kanQuillen_rightProperness
    (IsPullback.of_hasPullback colorProjection isoProjection) ⟨isoProjection_trivial.1⟩
  exact ⟨h.2 isoProjection_trivial.2, colorProjection_not_weq⟩

#print axioms baseChange_weq_of_kanFibration
#print axioms baseChange_trivial_kanFibration
#print axioms kanQuillen_rightProperness
#print axioms colorProjection_not_weq

#print axioms pointProductIso
#print axioms pointProduct_fibration

end Tests

end LeanFormalizations.Quasicategories.Cisinski3128
