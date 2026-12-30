module

import RiehlVerity.Quasicategories.FixedTargetYoneda
import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.FixedTargetYoneda
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev P : SSet.{0} := Δ[0]
private abbrev x : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev v : P ⟶ I := SSet.const x
private abbrev V := pullback (arrowEndpoint I 1) v
private abbrev q : V ⟶ I := pullback.fst (arrowEndpoint I 1) v ≫ arrowEndpoint I 0

-- On the walking arrow the join identity has the literal constant cylinder.
example :
    uncurry ((SSet.const (pointOvercategoryIdentity x) : P ⟶ _) ≫
      comparison x ≫ pullback.fst (arrowEndpoint I 1) v) = SSet.const x := by
  rw [← Category.assoc, comparison_identity, identity_cylinder]

-- The underlying map is the arrow leg of the published comma comparison.
example :
    comparison x ≫ pullback.fst (arrowEndpoint I 1) v =
      PointSlice.over x ≫ pullback.snd (𝟙 I ⊗ₘ v) (arrowEndpoints I) :=
  comparison_arrow x

private abbrev p : I ⊗ I ⟶ I := fst I I

private def sectionFamily : {s : V ⊗ I ⟶ I ⊗ I // s ≫ p = fst V I ≫ q} :=
  ⟨lift (fst V I ≫ q) (snd V I), CartesianMonoidalCategory.lift_fst _ _⟩

private def parameterizedSection : I ⟶ sectionSpace p q :=
  (sectionSpaceHomEquiv p q I).symm sectionFamily

-- A section with an independently moving coefficient over the walking arrow
-- still returns the whole parameter after comparison and evaluation.
example :
    parameterizedSection ≫ restriction x p ≫ pointOvercategorySectionEvaluation p x ≫
      pullback.fst p v ≫ snd I I = 𝟙 I := by
  rw [← Category.assoc (restriction x p) (pointOvercategorySectionEvaluation p x), evaluation_square,
    ← Category.assoc (evaluation x p) (pullback.fst p v),
    ← Category.assoc parameterizedSection (evaluation x p ≫ pullback.fst p v),
    evaluation_fst_eq_family]
  have h : (sectionSpaceHomEquiv p q I parameterizedSection).val = sectionFamily.val :=
    congrArg Subtype.val ((sectionSpaceHomEquiv p q I).apply_symm_apply sectionFamily)
  rw [h]
  simp only [sectionFamily, Category.assoc, CartesianMonoidalCategory.lift_snd,
    CartesianMonoidalCategory.whiskerRight_snd]

private def joinEdgeUnder : (simplicialJoinUnderRight P).obj P ⟶ Under.mk v :=
  Under.homMk (simplicialJoinStdIso 0 0).hom (by
    change simplicialJoinInr P P ≫ (simplicialJoinStdIso 0 0).hom = v
    rw [simplicialJoinStdIso_zero_zero_inr, stdSimplex.δ_zero_eq_const])

private def joinEdge : P ⟶ leftJoinExtensions v :=
  (simplicialJoinUnderRightAdjunction P).homEquiv P (Under.mk v) joinEdgeUnder

-- The comparison keeps the free source of the nonidentity edge at zero
-- although its fixed target is one.
example : joinEdge ≫ comparison x ≫ q ≠ v := by
  have hproj : joinEdge ≫ leftJoinExtensionsProjection v = simplicialJoinInl P P ≫ joinEdgeUnder.right :=
    simplicialJoinUnderRight_homEquiv_projection joinEdgeUnder
  rw [comparison_source, hproj]
  change simplicialJoinInl P P ≫ (simplicialJoinStdIso 0 0).hom ≠ v
  rw [simplicialJoinStdIso_zero_zero_inl, stdSimplex.δ_one_eq_const]
  intro h
  have e := congrArg SSet.yonedaEquiv h
  simp only [SSet.yonedaEquiv_const] at e
  exact Fin.zero_ne_one (stdSimplex.obj₀Equiv.symm.injective e)
