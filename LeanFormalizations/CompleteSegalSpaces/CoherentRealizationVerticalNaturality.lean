module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveVerticalNaturality
public import LeanFormalizations.CompleteSegalSpaces.VerticalSimplexMates

/-!
# Vertical naturality of coherent realization

Coherent realization carries the external product of a simplicial set `B` with
a vertical simplex `Δ[n]` to `B × I[n]`. The comparison is natural in both
variables. Naturality in the vertical ordinal is obtained by taking mates of
the corresponding naturality of the coherent nerve columns. This is the
external-product calculation in Riehl–Verity, *Elements of ∞-Category Theory*,
Proposition E.2.2(ii), citing Joyal–Tierney §2.11.
-/

public section

open CategoryTheory Functor MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

private noncomputable def sourceAdj (n : SimplexCategory) :
    externalStandardSimplexFunctors.{u}.obj n ⋙ coherentNerveRealization ⊣
      coherentNerve ⋙ horizontalColumnFunctors.{u}.obj (op n) :=
  (verticalSimplexAdjunction n.len).comp coherentNerveAdjunction

private def targetAdj (n : SimplexCategory) :
    (curriedTensor SSet.{u}).obj (ordinalGroupoidNerve.obj n) ⊣
      ihom (ordinalGroupoidNerve.{u}.obj n) :=
  ihom.adjunction _

private noncomputable def comparisonAt (n : SimplexCategory) :
    externalStandardSimplexFunctors.{u}.obj n ⋙ coherentNerveRealization ≅
      (curriedTensor SSet.{u}).obj (ordinalGroupoidNerve.obj n) :=
  (conjugateIsoEquiv (targetAdj n) (sourceAdj n)).symm
    (coherentNerveHorizontalColumnsIso.{u}.app (op n)).symm

private theorem sourceMate {m n : SimplexCategory} (f : m ⟶ n) :
    conjugateEquiv (sourceAdj.{u} n) (sourceAdj.{u} m)
        ((externalStandardSimplexFunctors ⋙ (whiskeringRight _ _ _).obj coherentNerveRealization).map f) =
      (horizontalColumnFunctors ⋙ (whiskeringLeft _ _ _).obj coherentNerve).map f.op := by
  change conjugateEquiv ((verticalSimplexAdjunction n.len).comp coherentNerveAdjunction)
    ((verticalSimplexAdjunction m.len).comp coherentNerveAdjunction)
      (whiskerRight (externalStandardSimplexFunctors.map f) coherentNerveRealization) = _
  rw [conjugateEquiv_whiskerRight, externalStandardSimplexFunctors_map_mate]
  rfl

private theorem targetMate {m n : SimplexCategory} (f : m ⟶ n) :
    conjugateEquiv (targetAdj.{u} n) (targetAdj.{u} m)
        ((ordinalGroupoidNerve ⋙ curriedTensor SSet.{u}).map f) =
      (ordinalGroupoidNerve.{u}.op ⋙ internalHom).map f.op :=
  rfl

private theorem comparisonMate (n : SimplexCategory) :
    conjugateEquiv (targetAdj.{u} n) (sourceAdj.{u} n) (comparisonAt n).hom =
      (coherentNerveHorizontalColumnsIso.{u}.app (op n)).inv :=
  (conjugateEquiv _ _).apply_symm_apply _

private noncomputable def realizationTensorLeftIso :
    externalStandardSimplexFunctors.{u} ⋙ (whiskeringRight _ _ _).obj coherentNerveRealization ≅
      ordinalGroupoidNerve.{u} ⋙ curriedTensor SSet.{u} :=
  NatIso.ofComponents comparisonAt (fun {m n} f ↦ by
    apply (conjugateEquiv (targetAdj n) (sourceAdj m)).injective
    rw [← conjugateEquiv_comp (targetAdj n) (sourceAdj n) (sourceAdj m),
      ← conjugateEquiv_comp (targetAdj n) (targetAdj m) (sourceAdj m),
      comparisonMate, sourceMate, targetMate, comparisonMate]
    exact (coherentNerveHorizontalColumnsIso.inv.naturality f.op).symm)

private def tensoringSymmetryIso : curriedTensor SSet.{u} ≅ tensoringRight SSet.{u} :=
  NatIso.ofComponents (fun K ↦ BraidedCategory.tensorLeftIsoTensorRight K)
    (fun f ↦ by
      apply NatTrans.ext
      funext B
      exact BraidedCategory.braiding_naturality_left f B)

/-- The external-product realization formula is natural in the vertical ordinal,
with each comparison itself natural in the horizontal simplicial set. -/
noncomputable def coherentNerveRealizationExternalStandardSimplexFunctorsIso :
    externalStandardSimplexFunctors.{u} ⋙ (whiskeringRight _ _ _).obj coherentNerveRealization ≅
      ordinalGroupoidNerve.{u} ⋙ tensoringRight SSet.{u} :=
  realizationTensorLeftIso ≪≫ isoWhiskerLeft ordinalGroupoidNerve tensoringSymmetryIso

private theorem conjugateEquiv_leftComparison
    {C D : Type*} [Category* C] [Category* D]
    {L L' : C ⥤ D} {R R' : D ⥤ C}
    (a : L ⊣ R) (b : L' ⊣ R') (e : R ≅ R') :
    conjugateEquiv b a ((a.ofNatIsoRight e).leftAdjointUniq b).hom = e.inv := by
  apply NatTrans.ext
  funext Y
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply, conjugateEquiv_counit]
  exact Adjunction.leftAdjointUniq_hom_app_counit (a.ofNatIsoRight e) b Y

private theorem comparisonAt_eq_leftAdjointUniq (n : ℕ) :
    comparisonAt.{u} ⦋n⦌ =
      ((sourceAdj.{u} ⦋n⦌).ofNatIsoRight (coherentNerveHorizontalColumnIso n)).leftAdjointUniq
        (targetAdj ⦋n⦌) := by
  apply Iso.ext
  apply (conjugateEquiv (targetAdj.{u} ⦋n⦌) (sourceAdj.{u} ⦋n⦌)).injective
  rw [comparisonMate, conjugateEquiv_leftComparison, coherentNerveHorizontalColumnsIso_app]

/-- The vertically natural comparison recovers the original realization
comparison in every vertical degree. -/
theorem coherentNerveRealizationExternalStandardSimplexFunctorsIso_app (n : ℕ) :
    coherentNerveRealizationExternalStandardSimplexFunctorsIso.{u}.app ⦋n⦌ =
      coherentNerveRealizationExternalStandardSimplexIso n := by
  change comparisonAt.{u} ⦋n⦌ ≪≫
    BraidedCategory.tensorLeftIsoTensorRight (ordinalGroupoidNerve.obj ⦋n⦌) = _
  rw [comparisonAt_eq_leftAdjointUniq, coherentNerveRealizationExternalStandardSimplexIso_eq]
  rfl

-- Both vertical vertex inclusions induce the corresponding product maps.
example (i : Fin 2) (B : SSet.{u}) :
    let face : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ i
    coherentNerveRealization.map ((externalStandardSimplexFunctors.map face).app B) ≫
        (coherentNerveRealizationExternalStandardSimplexIso 1).hom.app B =
      (coherentNerveRealizationExternalStandardSimplexIso 0).hom.app B ≫
        ((tensoringRight SSet.{u}).map (ordinalGroupoidNerve.map face)).app B := by
  dsimp only
  have naturality := NatTrans.congr_app
    (coherentNerveRealizationExternalStandardSimplexFunctorsIso.{u}.hom.naturality
      (SimplexCategory.δ i)) B
  change coherentNerveRealization.map
      ((externalStandardSimplexFunctors.map (SimplexCategory.δ i)).app B) ≫
        (coherentNerveRealizationExternalStandardSimplexFunctorsIso.app ⦋1⦌).hom.app B =
    (coherentNerveRealizationExternalStandardSimplexFunctorsIso.app ⦋0⦌).hom.app B ≫
      ((tensoringRight SSet.{u}).map (ordinalGroupoidNerve.map (SimplexCategory.δ i))).app B
    at naturality
  rw [coherentNerveRealizationExternalStandardSimplexFunctorsIso_app,
    coherentNerveRealizationExternalStandardSimplexFunctorsIso_app] at naturality
  exact naturality

end LeanFormalizations.CompleteSegalSpaces
