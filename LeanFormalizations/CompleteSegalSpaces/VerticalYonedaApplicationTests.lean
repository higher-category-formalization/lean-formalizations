module

import LeanFormalizations.CompleteSegalSpaces.VerticalYonedaApplication

open CategoryTheory Limits Opposite MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.CompleteSegalSpaces.ReedySliceRestriction (family)
open LeanFormalizations.CompleteSegalSpaces.VerticalYonedaApplication
open scoped Simplicial

noncomputable section

private abbrev P : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev X := verticallyDiscrete.obj I
private abbrev a : Vertex X := (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : I _⦋0⦌)
private abbrev R := covariantRepresentable X a
private abbrev g : R ⟶ X := covariantRepresentableProjection X a
private abbrev i : vertexObject ⟶ R := covariantRepresentableIdentityMap X a
private abbrev E := R ⊗ verticalParameter I
private abbrev p : E ⟶ X := fst R (verticalParameter I) ≫ g
private abbrev v : P ⟶ X.obj (op ⦋0⦌) := SSet.const a

private def sample : I ⟶ verticalSliceMappingSpace p g :=
  (verticalSliceMappingSpaceHomEquiv p g I).symm ⟨𝟙 E, Category.id_comp _⟩

private theorem sample_family : family p g sample = 𝟙 E :=
  congrArg Subtype.val ((verticalSliceMappingSpaceHomEquiv p g I).apply_symm_apply _)

private abbrev values : I ⟶ pullback (p.app (op ⦋0⦌)) v :=
  sample ≫ covariantYonedaEvaluation p a

-- The product coefficient remembers the actual representable point and an
-- independently moving vertical edge. Compute the composite through the fiber.
private theorem values_first :
    values ≫ pullback.fst (p.app (op ⦋0⦌)) v = (pointWithParameter i I).app (op ⦋0⦌) := by
  rw [values, covariantYonedaEvaluation_throughFiber, Category.assoc, objectFiberIso_fst,
    parameterHomEquiv_app, ← NatTrans.comp_app, Category.assoc, familyInFiber_fst, sample_family,
    Category.comp_id, pointWithParameter_comp, pointInFiber_fst]

example :
    values ≫ pullback.fst (p.app (op ⦋0⦌)) v ≫ (fst R (verticalParameter I)).app (op ⦋0⦌) =
      stdSimplex.isTerminalObj₀.from I ≫ verticalPoint i := by
  rw [← Category.assoc, values_first, ← NatTrans.comp_app, pointWithParameter_mark,
    NatTrans.comp_app, verticalPoint]
  have h : (vertexObjectIsTerminal.from (verticalParameter I)).app (op ⦋0⦌) =
      stdSimplex.isTerminalObj₀.from I ≫ verticalPointIso.hom :=
    (stdSimplex.isTerminalObj₀.ofIso verticalPointIso).hom_ext _ _
  rw [h, Category.assoc]

private theorem values_parameter :
    values ≫ pullback.fst (p.app (op ⦋0⦌)) v ≫ (snd R (verticalParameter I)).app (op ⦋0⦌) =
      𝟙 I := by
  rw [← Category.assoc, values_first, ← NatTrans.comp_app, pointWithParameter_parameter]
  rfl

-- Collapsing the vertical parameter to vertex zero would change the value
-- at vertex one even with the base point and the selected arrow fixed.
example :
    values ≫ pullback.fst (p.app (op ⦋0⦌)) v ≫ (snd R (verticalParameter I)).app (op ⦋0⦌) ≠
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : I ⟶ I) := by
  rw [values_parameter]
  intro h
  let j : P ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
  have e := congrArg (j ≫ ·) h
  rw [Category.comp_id, SSet.comp_const] at e
  have w := congrArg SSet.yonedaEquiv e
  simp only [j, SSet.yonedaEquiv_const] at w
  exact Fin.zero_ne_one (stdSimplex.obj₀Equiv.symm.injective w.symm)
