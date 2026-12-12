module

public import LeanFormalizations.CompleteSegalSpaces.ReedyCotensor
public import LeanFormalizations.CompleteSegalSpaces.RelativeReedyFibrations
public import LeanFormalizations.CompleteSegalSpaces.RowZeroAdjunction
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The vertical counit on horizontal columns

For a Reedy fibrant simplicial space, restriction along a vertical
Kan-anodyne map lifts against every horizontal monomorphism. Apply this
to the first vertex of a vertical simplex. The counit from the vertically
discrete zero row is a section of the resulting evaluation in each
horizontal column, hence a categorical anodyne extension in that column.

This is a columnwise comparison for the adjunction (E.2.3) in
Riehl–Verity, *Elements of ∞-Category Theory*, E.2.2(i)–(ii), using the
Reedy hypotheses of C.5.5 and E.2.1(i). It does not require the Segal
or completeness conditions.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- For a Reedy fibration, relative restriction along a vertical anodyne
extension lifts against every horizontal monomorphism. -/
theorem rlp_monomorphisms_relativeHorizontalRestriction_transpose
    {X Y : BisimplicialSet.{u}} {f : X ⟶ Y} (hf : IsReedyFibration f)
    {A B : SSet.{u}} {j : A ⟶ B} (hj : SSet.anodyneExtensions j) :
    (monomorphisms SSet).rlp
      (relativeHorizontalRestriction (horizontalColumnFunctors.flip.map f) j) := by
  intro K L i hi
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose f i j).1
  let : Fibration (relativeHorizontalRestriction f i) :=
    (isReedyFibration_iff_relativeHorizontalRestriction_mono f).1 hf i
  exact hj _ (mem_fibrations _)

/-- For a Reedy fibrant object, restriction along a vertical anodyne
extension lifts against every horizontal monomorphism. -/
theorem rlp_monomorphisms_horizontalRestriction_transpose
    {X : BisimplicialSet.{u}} (hX : IsReedyFibrant X)
    {A B : SSet.{u}} {j : A ⟶ B} (hj : SSet.anodyneExtensions j) :
    (monomorphisms SSet).rlp (horizontalRestriction (transposeSimplicialSpace X) j) := by
  intro K L i hi
  apply (horizontalRestriction_hasLiftingProperty_iff_transpose X i j).1
  let : Fibration (horizontalRestriction X i) :=
    horizontalRestriction_fibration_of_isReedyFibrant hX i
  exact hj _ (mem_fibrations _)

/-- Yoneda identifies restriction between representable weights with
the corresponding simplicial operator. -/
@[expose]
def horizontalRestrictionStdSimplexArrowIso (X : BisimplicialSet.{u}) {m n : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    Arrow.mk (horizontalRestriction X (SSet.stdSimplex.map θ)) ≅ Arrow.mk (X.map θ.op) :=
  Arrow.isoMk (horizontalWeightedLimitStdSimplex X n) (horizontalWeightedLimitStdSimplex X m)
    (by
      ext d a
      exact SSet.yonedaEquiv_naturality θ a)

/-- Evaluating the first vertical vertex maps the horizontal column of
vertical `n`-simplices to the zero row and lifts against every mono. -/
theorem rlp_monomorphisms_horizontalColumn_firstVertex
    {X : BisimplicialSet.{u}} (hX : IsReedyFibrant X) (n : ℕ) :
    (monomorphisms SSet).rlp ((transposeSimplicialSpace X).map
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) :=
  ((monomorphisms SSet).rlp.arrow_mk_iso_iff
    (horizontalRestrictionStdSimplexArrowIso (transposeSimplicialSpace X) _)).1
      (rlp_monomorphisms_horizontalRestriction_transpose hX
        (Quasicategories.leftAnodyneExtensions_le_anodyneExtensions _
          (Quasicategories.leftAnodyneExtensions_initialVertex n)))

/-- Evaluating any vertex retracts the vertical counit on each column,
without a fibrancy hypothesis. -/
theorem horizontalColumn_verticallyDiscreteCounit_comp_vertex
    (X : BisimplicialSet.{u}) {n : ℕ} (v : ⦋0⦌ ⟶ ⦋n⦌) :
    (horizontalColumnFunctor n).map (verticallyDiscreteAdjRowZero.counit.app X) ≫
      (transposeSimplicialSpace X).map v.op = 𝟙 (rowZero.obj X) := by
  apply NatTrans.ext
  funext m
  change ((verticallyDiscreteAdjRowZero.counit.app X).app m).app (op ⦋n⦌) ≫
      (X.obj m).map v.op = 𝟙 ((X.obj m).obj (op ⦋0⦌))
  have h : v ≫ SimplexCategory.isTerminalZero.from ⦋n⦌ = 𝟙 ⦋0⦌ :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  rw [verticallyDiscreteAdjRowZero_counit_app, ← Functor.map_comp, ← op_comp, h, op_id,
    (X.obj m).map_id]

/-- For a Reedy fibrant simplicial space the actual vertical counit
is categorical anodyne on every horizontal column. -/
theorem categoricalAnodyneExtensions_horizontalColumn_verticallyDiscreteCounit
    {X : BisimplicialSet.{u}} (hX : IsReedyFibrant X) (n : ℕ) :
    SSet.categoricalAnodyneExtensions
      ((horizontalColumnFunctor n).map (verticallyDiscreteAdjRowZero.counit.app X)) := by
  let c : rowZero.obj X ⟶ (horizontalColumnFunctor n).obj X :=
    (horizontalColumnFunctor n).map (verticallyDiscreteAdjRowZero.counit.app X)
  let v := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0
  let e : (horizontalColumnFunctor n).obj X ⟶ rowZero.obj X := (transposeSimplicialSpace X).map v.op
  have hs : c ≫ e = 𝟙 (rowZero.obj X) := horizontalColumn_verticallyDiscreteCounit_comp_vertex X v
  have he : SSet.categoricalEquivalences e := SSet.categoricalEquivalence_of_rlp_monomorphisms
    (rlp_monomorphisms_horizontalColumn_firstVertex hX n)
  change SSet.categoricalAnodyneExtensions c
  refine ⟨mono_of_mono_fac hs, SSet.categoricalEquivalences.of_postcomp c e he ?_⟩
  rw [hs]
  exact SSet.categoricalEquivalences.id_mem _

-- In the coherent nerve of the two-object ordinal groupoid, the vertical
-- edge from zero to one and the constant edge at zero share a first vertex.
-- Evaluation lifts all monos even though it is not injective on vertices.
open MonoidalCategory CartesianMonoidalCategory in
example :
    let J := ordinalGroupoidNerve.{0}.obj ⦋1⦌
    let X := coherentNerve.obj J
    let v := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
    let e := (transposeSimplicialSpace X).map v.op
    (monomorphisms SSet).rlp e ∧ ¬ Function.Injective (e.app (op ⦋0⦌)) ∧
      SSet.categoricalAnodyneExtensions
        ((horizontalColumnFunctor 1).map (verticallyDiscreteAdjRowZero.counit.app X)) := by
  intro J X v e
  let : SSet.Quasicategory J :=
    inferInstanceAs (nerve (Codiscrete (ULift.{0} (Fin 2)))).Quasicategory
  have hX : IsReedyFibrant X := coherentNerve_isReedyFibrant_of_quasicategory J
  refine ⟨rlp_monomorphisms_horizontalColumn_firstVertex hX 1, ?_,
    categoricalAnodyneExtensions_horizontalColumn_verticallyDiscreteCounit hX 1⟩
  let E := coherentNerveSimplexEquiv J ⦋0⦌ ⦋1⦌
  let p := snd (Δ[0] : SSet.{0}) J
  let z := SimplexCategory.const ⦋1⦌ ⦋1⦌ 0
  let x := E.symm p
  let y := E.symm (p ≫ ordinalGroupoidNerve.map z)
  have he : e.app (op ⦋0⦌) x = e.app (op ⦋0⦌) y := by
    change ((coherentNerve.obj J).obj (op ⦋0⦌)).map v.op x =
      ((coherentNerve.obj J).obj (op ⦋0⦌)).map v.op y
    apply (coherentNerveSimplexEquiv J ⦋0⦌ ⦋0⦌).injective
    unfold x y E
    rw [coherentNerveSimplexEquiv_vertical, coherentNerveSimplexEquiv_vertical,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hv : v ≫ z = v := SimplexCategory.Hom.ext_zero_left _ _ rfl
    unfold p
    rw [whiskerLeft_snd, whiskerLeft_snd_assoc, ← ordinalGroupoidNerve.map_comp, hv]
  intro hinj
  have h : p = p ≫ ordinalGroupoidNerve.map z := E.symm.injective (hinj he)
  let a := SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 1)
  let b := Codiscrete.functor fun _ : Fin 1 ↦ ULift.up.{0} (1 : Fin 2)
  let t : (Δ[0] ⊗ J : SSet.{0}) _⦋0⦌ := (a, b)
  have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) t
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun t : J _⦋0⦌ ↦ (t.obj 0).as.down) h₀)

end LeanFormalizations.CompleteSegalSpaces
