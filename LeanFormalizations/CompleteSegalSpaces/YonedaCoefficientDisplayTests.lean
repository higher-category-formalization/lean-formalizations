module

import LeanFormalizations.CompleteSegalSpaces.YonedaCoefficientDisplay
import LeanFormalizations.Quasicategories.EdgeTransport

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.CompleteSegalSpaces.ReedySliceRestriction (family)
open LeanFormalizations.Quasicategories (pullback_fst_after_point_cast)
open scoped Simplicial

noncomputable section

private abbrev X : BisimplicialSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj ((Functor.const SimplexCategoryᵒᵖ).obj (Bool : Type))
private abbrev I : SSet.{0} := Δ[1]
private abbrev T := verticalParameter I
private abbrev a : Vertex X := false
private abbrev R := covariantRepresentable X a
private abbrev r : R ⟶ X := covariantRepresentableProjection X a
private abbrev i : vertexObject ⟶ R := covariantRepresentableIdentityMap X a
private abbrev E := R ⊗ T
private abbrev p : E ⟶ X := fst R T ≫ r

private def sample : I ⟶ verticalSliceMappingSpace p r :=
  (verticalSliceMappingSpaceHomEquiv p r I).symm ⟨𝟙 E, Category.id_comp _⟩

private theorem sample_family : family p r sample = 𝟙 E :=
  congrArg Subtype.val ((verticalSliceMappingSpaceHomEquiv p r I).apply_symm_apply _)

private abbrev reindexedSection := sample ≫ (reindexedCoefficientSectionsIso p r).inv
private abbrev values := reindexedSection ≫ verticalSlicePointEvaluation (pullback.snd p r) (𝟙 R) i ≫
  (covariantCoefficientIdentityFiberIso p a).hom

example : family (pullback.snd p r) (𝟙 R) reindexedSection ≫ pullback.fst p r = 𝟙 E := by
  rw [reindexedCoefficientSectionsIso_inv_family, pullback.lift_fst, sample_family]

private theorem values_eq : values = sample ≫ covariantYonedaEvaluation p a := by
  simp only [values, reindexedSection, Category.assoc,
    reindexedCoefficientSectionsIso_covariantYonedaEvaluation, Iso.inv_hom_id_assoc]

-- The second coordinate of application on this family is the whole vertical interval.
private theorem values_parameter :
    values ≫ pullback.fst (p.app (op ⦋0⦌)) (SSet.const a) ≫ (snd R T).app (op ⦋0⦌) =
      verticallyDiscreteAdjRowZero.unit.app I := by
  rw [values_eq, covariantYonedaEvaluation]
  have hcast := pullback_fst_after_point_cast (p.app (op ⦋0⦌))
    (covariantRepresentableIdentityMap_projection X a)
  have hcast' := congrArg (· ≫ (snd R T).app (op ⦋0⦌)) hcast
  simp only [Category.assoc] at hcast'
  simp only [Category.assoc, hcast', verticalSlicePointEvaluation, pullback.lift_fst_assoc]
  let g := sample ≫ pullback.fst (((ihom R).map p).app (op ⦋0⦌)) (verticalDiagramPoint r)
  let t := (verticalParameterHomEquiv I ((ihom R).obj E)).symm g
  let j := lift (vertexObjectIsTerminal.from T ≫ i) (𝟙 T)
  have ht : verticalParameterHomEquiv I ((ihom R).obj E) t = g := Equiv.apply_symm_apply _ _
  have hf : uncurry t = 𝟙 E := sample_family
  have happ : j ≫ uncurry t = t ≫ evaluationAtPoint i E := by
    rw [uncurry_eq, evaluationAtPoint, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
      simp [j, ← Category.assoc, vertexObjectIsTerminal.hom_ext
        (t ≫ vertexObjectIsTerminal.from _) (vertexObjectIsTerminal.from T)]
    · simp [j]
  have hpost {B C : BisimplicialSet.{0}} (f : T ⟶ B) (k : B ⟶ C) :
      verticalParameterHomEquiv I C (f ≫ k) = verticalParameterHomEquiv I B f ≫ k.app (op ⦋0⦌) := by
    change (verticallyDiscreteAdjRowZero.homEquiv I (transposeSimplicialSpace C))
      (horizontalColumnFunctors.flip.map f ≫ horizontalColumnFunctors.flip.map k) = _
    exact verticallyDiscreteAdjRowZero.homEquiv_naturality_right (X := I)
      (horizontalColumnFunctors.flip.map f) (horizontalColumnFunctors.flip.map k)
  change (g ≫ (evaluationAtPoint i E).app (op ⦋0⦌)) ≫ (snd R T).app (op ⦋0⦌) = _
  rw [← ht, ← hpost, ← happ, hf, Category.comp_id, ← hpost]
  dsimp only [j]
  rw [CartesianMonoidalCategory.lift_snd]
  change (verticallyDiscreteAdjRowZero.homEquiv I _)
    (horizontalColumnFunctors.flip.map (𝟙 T)) = _
  rw [CategoryTheory.Functor.map_id, Adjunction.homEquiv_apply]
  exact Category.comp_id _

example :
    values ≫ pullback.fst (p.app (op ⦋0⦌)) (SSet.const a) ≫ (snd R T).app (op ⦋0⦌) ≠
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : I ⟶ I) := by
  rw [values_parameter]
  intro h
  let _ : IsIso verticallyDiscreteAdjRowZero.{0}.unit := verticallyDiscreteAdjRowZero_unit_isIso
  have hid : 𝟙 I = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : I ⟶ I) := by
    have hc := congrArg (inv (verticallyDiscreteAdjRowZero.unit.app I) ≫ ·) h
    rwa [IsIso.inv_hom_id, SSet.comp_const] at hc
  let v : (Δ[0] : SSet.{0}) ⟶ I := SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))
  have w := congrArg SSet.yonedaEquiv (congrArg (v ≫ ·) hid)
  rw [Category.comp_id, SSet.comp_const] at w
  simp only [v, SSet.yonedaEquiv_const] at w
  exact Fin.zero_ne_one (SSet.stdSimplex.obj₀Equiv.symm.injective w.symm)

private theorem r_vertex (t : (R.obj (op ⦋0⦌)).obj (op ⦋0⦌)) :
    (r.app (op ⦋0⦌)).app (op ⦋0⦌) t = a := by
  rw [covariantRepresentableProjection_objEquiv]
  exact (covariantRepresentableObjEquiv X a 0 _ t).property.trans (vertexInColumn_zero X a)

-- The coefficient has no value at the other base point.
private abbrev otherPoint : (Δ[0] : SSet.{0}) ⟶ X.obj (op ⦋0⦌) := SSet.const (true : Vertex X)

example : IsEmpty ((pullback (p.app (op ⦋0⦌)) otherPoint).obj (op ⦋0⦌)) := by
  refine ⟨fun t => Bool.false_ne_true ?_⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := p.app (op ⦋0⦌)) (g := otherPoint)) (op ⦋0⦌)) t
  change (r.app (op ⦋0⦌)).app (op ⦋0⦌)
    (((fst R T).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((pullback.fst (p.app (op ⦋0⦌)) otherPoint).app (op ⦋0⦌) t)) = true at h
  exact (r_vertex _).symm.trans h
