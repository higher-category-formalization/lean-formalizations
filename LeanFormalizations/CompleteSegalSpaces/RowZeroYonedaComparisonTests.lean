module

import LeanFormalizations.CompleteSegalSpaces.RowZeroYonedaComparison
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.CompleteSegalSpaces.RowZeroYoneda
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev P : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev B := simplicialJoin P I
private abbrev X := verticallyDiscrete.obj B
private abbrev a : B _⦋0⦌ := SSet.yonedaEquiv (simplicialJoinInl P I)
private abbrev v : P ⟶ B := SSet.const a

private theorem vertex_const : v = simplicialJoinInl P I :=
  (SSet.yonedaEquiv_symm_zero a).symm.trans
    ((SSet.yonedaEquiv (X := B)).symm_apply_apply (simplicialJoinInl P I))

private def underFamily : (simplicialJoinUnderLeft P).obj I ⟶ Under.mk v :=
  Under.homMk (𝟙 B) ((Category.comp_id (simplicialJoinInl P I)).trans vertex_const.symm)

private def joinFamily : I ⟶ joinExtensions v :=
  (simplicialJoinUnderLeftAdjunction P).homEquiv I (Under.mk v) underFamily

private theorem joinFamily_projection :
    joinFamily ≫ joinExtensionsProjection v = simplicialJoinInr P I := by
  have h := simplicialJoinUnderLeft_homEquiv_projection underFamily
  change joinFamily ≫ joinExtensionsProjection v = simplicialJoinInr P I ≫ 𝟙 B at h
  exact h.trans (Category.comp_id _)

private def cssFamily : I ⟶ rowZero.obj (covariantRepresentable X a) :=
  joinFamily ≫ (joinIso X a).inv

private def targetFamily : I ⟶ B :=
  cssFamily ≫ rowZero.map (YonedaArrowComparison.joinToArrow X a) ≫
    (arrowIso X a).hom ≫ fixedSourceArrowsTarget (X := B) a

-- On the join of a point and a genuine edge, the free target of the
-- family is the whole edge in the right-hand summand.
private theorem targetFamily_eq : targetFamily = simplicialJoinInr P I := by
  rw [targetFamily, ← Category.assoc (rowZero.map (YonedaArrowComparison.joinToArrow X a))
      (arrowIso X a).hom, comparison, Category.assoc (joinIso X a).hom,
    pointUndercategoryToFixedSourceArrows_target]
  change (joinFamily ≫ (joinIso X a).inv) ≫ (joinIso X a).hom ≫ joinExtensionsProjection v = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, joinFamily_projection]

-- Every arrow of the family goes from the left summand to the right.
-- The color map detects the wrong endpoint even at a single parameter vertex.
example (i : P ⟶ I) : i ≫ targetFamily ≠ v := by
  intro h
  have projected := congrArg (· ≫ simplicialJoinColor P I) h
  rw [Category.assoc, targetFamily_eq, simplicialJoinInr_color, vertex_const,
    simplicialJoinInl_color, stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const] at projected
  simp only [SSet.comp_const] at projected
  have endpoints := congrArg SSet.yonedaEquiv projected
  simp only [SSet.yonedaEquiv_const] at endpoints
  exact Fin.zero_ne_one (stdSimplex.obj₀Equiv.symm.injective endpoints.symm)

-- The independently marked CSS arrow still gives the literal constant cylinder.
example :
    uncurry (rowZero.map (YonedaArrowComparison.constantArrowPoint X a) ≫
      (arrowIso X a).hom ≫ fixedSourceArrowsInclusion (X := B) a) =
      (SSet.const a : I ⊗ P ⟶ B) :=
  arrowIso_identity_cylinder X a
