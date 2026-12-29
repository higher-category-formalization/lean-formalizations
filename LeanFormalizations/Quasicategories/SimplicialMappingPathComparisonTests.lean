module

import LeanFormalizations.Quasicategories.SimplicialMappingPathComparison
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed CartesianMonoidalCategory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories.SimplicialMappingPath
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint leftCylinderEndpoint)
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev O : SSet.{0} := Δ[0]
private abbrev Y : SSet.{0} := coherentIso
private abbrev f : Arrow SSet.{0} := Arrow.mk (𝟙 Y)
private abbrev g : Arrow SSet.{0} := Arrow.mk (𝟙 O)
private abbrev collapse : Y ⟶ O := stdSimplex.isTerminalObj₀.from _
private def a : f ⟶ g := Arrow.homMk collapse collapse (by simp)

private instance coherentIsoKan : Y.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))
private instance collapse_fibration : Fibration collapse :=
  (isFibrant_iff_of_isTerminal collapse stdSimplex.isTerminalObj₀).1 coherentIsoKan

private abbrev edge : I ⟶ Y := SSet.yonedaEquiv.symm coherentIso.hom.edge
private abbrev v₀ : O ⟶ Y := coherentIso.sourceInclusion
private abbrev v₁ : O ⟶ Y := SSet.const coherentIso.x₁
private abbrev p : O ⟶ paths Y := curry (fst I O ≫ edge)

private theorem p_initial : p ≫ arrowEndpoint Y 0 = v₀ := by
  rw [curry_arrowEndpoint, ← Category.assoc]
  change lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 O) ≫ fst I O ≫ edge = _
  rw [lift_fst_assoc, ← stdSimplex.δ_one_eq_const, stdSimplex.δ_comp_yonedaEquiv_symm,
    coherentIso.hom.src_eq]
  change _ = coherentIso.sourceInclusion
  rw [coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_symm_zero]

private theorem p_terminal : p ≫ arrowEndpoint Y 1 = v₁ := by
  rw [curry_arrowEndpoint, ← Category.assoc]
  change lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 O) ≫ fst I O ≫ edge = _
  rw [lift_fst_assoc, ← stdSimplex.δ_zero_eq_const, stdSimplex.δ_comp_yonedaEquiv_symm,
    coherentIso.hom.tgt_eq]
  rfl

private def w : O ⟶ obj f.hom := pullback.lift p v₀ (by
  change p ≫ arrowEndpoint Y 0 = v₀ ≫ 𝟙 Y
  rw [p_initial, Category.comp_id])

-- The original mapping path joins the two distinct vertices of the walking isomorphism.
example : w ≫ source f.hom = v₀ ∧ w ≫ target f.hom = v₁ := by
  refine ⟨pullback.lift_snd .., ?_⟩
  change (w ≫ path f.hom) ≫ arrowEndpoint Y 1 = v₁
  rw [show w ≫ path f.hom = p from pullback.lift_fst .., p_terminal]

private theorem left_rlp : (MorphismProperty.monomorphisms SSet.{0}).rlp (sourceComparison a) := by
  have : Fibration a.right := collapse_fibration
  exact sourceComparison_rlp a

private theorem right_fibration : Fibration (targetComparison a) := by
  have : Fibration a.left := collapse_fibration
  have : Fibration a.right := collapse_fibration
  exact targetComparison_fibration a

private abbrev testInclusion : O ⟶ I := stdSimplex.δ (1 : Fin 2)
private abbrev retraction : I ⟶ O := stdSimplex.isTerminalObj₀.from _
private theorem retraction_eq : testInclusion ≫ retraction = 𝟙 O :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

-- The source gap is the actual pullback map and supplies a lift over a specified path.
example : let b := retraction ≫ w ≫ sourceComparison a
    ∃ l : I ⟶ obj f.hom, testInclusion ≫ l = w ∧
      l ≫ sourceComparison a = b := by
  intro b
  let sq : CommSq w testInclusion (sourceComparison a) b := ⟨by
    rw [← Category.assoc, retraction_eq, Category.id_comp]⟩
  let : HasLiftingProperty testInclusion (sourceComparison a) := left_rlp _ inferInstance
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

-- The other gap lifts against the actual first horn (identified with the source vertex).
example : let b := retraction ≫ w ≫ targetComparison a
    ∃ l : I ⟶ obj f.hom, testInclusion ≫ l = w ∧
      l ≫ targetComparison a = b := by
  intro b
  let sq : CommSq w testInclusion (targetComparison a) b := ⟨by
    rw [← Category.assoc, retraction_eq, Category.id_comp]⟩
  have hi : anodyneExtensions testInclusion := by
    change anodyneExtensions (stdSimplex.δ (1 : Fin 2))
    rw [← LeanFormalizations.Quasicategories.initialVertexHornIso_hom_ι]
    exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _) (anodyneExtensions.horn_ι 0)
  let : HasLiftingProperty testInclusion (targetComparison a) :=
    hi _ ((SSet.modelCategoryQuillen.fibration_iff _).1 right_fibration)
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

example : List Lean.Name := [``paths, ``obj, ``path, ``source, ``target, ``path_initial,
  ``constantPath, ``constantPath_endpoint, ``inclusion, ``inclusion_source, ``inclusion_path,
  ``inclusion_target, ``map, ``map_path, ``map_source, ``map_target, ``functor,
  ``sourceNat, ``targetNat, ``pathNat, ``constantPath_naturality, ``inclusionNat,
  ``sourceComparison, ``targetComparison, ``sourceComparison_fst, ``sourceComparison_snd,
  ``targetComparison_fst, ``targetComparison_snd, ``sourceComparison_rlp,
  ``targetComparison_fibration, ``isLimit_mapCone_of_projections]
