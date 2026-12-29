module

import LeanFormalizations.Quasicategories.RelativeTargetComparison
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory Limits EnrichedCategory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open HomotopicalAlgebra MorphismProperty SSet Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.RelativeTargetComparisonTests

open RightMappingComparison FixedFunctionMappingSpace SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev O := (Δ[0] : SSet.{0})
private abbrev I := (Δ[1] : SSet.{0})
private abbrev T := ⊤_ SSet.{0}
private abbrev J := coherentIso.{0}
private abbrev U := 𝟙_ SSet.{0}
private abbrev a := asSCat O
private abbrev b := asSCat I
private abbrev c := asSCat T
private abbrev c' := asSCat J
private abbrev r : O ⟶ I := stdSimplex.δ 1
private abbrev stage : a ⟶ b := walkingSimplicialArrow.map r
private abbrev inc : T ⟶ J := SSet.const coherentIso.x₀
private abbrev q : J ⟶ T := terminal.from _
private abbrev u : c ⟶ c' := walkingSimplicialArrow.map inc
private abbrev p' : c' ⟶ c := walkingSimplicialArrow.map q
private abbrev p : c ⟶ c := 𝟙 c
private abbrev v : c ⟶ c := 𝟙 c
private theorem targetSquare : CommSq p u v p' := by
  constructor
  change (𝟙 c) ≫ (𝟙 c) = u ≫ p'
  rw [Category.id_comp, ← Functor.map_comp]
  have e : inc ≫ q = 𝟙 T := terminal.hom_ext _ _
  rw [e, CategoryTheory.Functor.map_id]
  rfl

-- The attachment adjoins the interval hom along its initial vertex. The old
-- source prescription is the complete original old category.
private abbrev h : IsPushout stage (𝟙 a) (𝟙 b) stage := IsPushout.of_id_snd
private abbrev lower : b ⟶ c := walkingSimplicialArrow.map (terminal.from I)
private abbrev φ : b → c := lower.obj
private def boundary : RelativeBoundary ((𝟙 a) ≫ stage) p φ where
  old := stage ≫ lower
  lower := lower
  old_obj := rfl
  lower_obj := rfl
private abbrev boundary' := targetBoundary targetSquare boundary
private abbrev changeOld := stageTargetMap targetSquare stage boundary boundary' rfl rfl
private abbrev changeAll := strictTargetMap targetSquare boundary boundary' rfl rfl

private def oldTerminal : IsTerminal (strictExtensionSpace (shrinkBoundary stage boundary)) :=
  strictIdentityIsTerminal _ (Category.comp_id _)
private def oldTerminal' : IsTerminal (strictExtensionSpace (shrinkBoundary stage boundary')) :=
  strictIdentityIsTerminal _ (by
    change ((stage ≫ lower) ≫ u) ≫ p' = stage ≫ (lower ≫ v)
    rw [Category.assoc, ← targetSquare.w, Category.id_comp, Category.comp_id, Category.comp_id])

private instance : Fibration q := (modelCategoryQuillen.fibration_iff _).2
  (antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from)
private instance : J.KanComplex := (isFibrant_iff J).2 (inferInstance : Fibration q)
private instance : T.KanComplex := by
  apply (isFibrant_iff T).2
  rw [show terminal.from T = 𝟙 T from terminal.hom_ext _ _]
  infer_instance
private instance : (strictExtensionSpace (shrinkBoundary stage boundary)).KanComplex := by
  apply (isFibrant_iff _).2
  let _ := isIso_of_isTerminal oldTerminal terminalIsTerminal (terminal.from _)
  infer_instance
private instance : (strictExtensionSpace (shrinkBoundary stage boundary')).KanComplex := by
  apply (isFibrant_iff _).2
  let _ := isIso_of_isTerminal oldTerminal' terminalIsTerminal (terminal.from _)
  infer_instance

private theorem iso_inv {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] : HasSimplicialHomotopyInverse f :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms f (rlp_of_isIso _ _)
private theorem inc_inv : HasSimplicialHomotopyInverse inc := homotopyInverse_of_terminal_comparison inc
  (by rw [show terminal.from T = 𝟙 T from terminal.hom_ext _ _]; exact iso_inv _) <|
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ coherentIso.rlp_terminal_from
private theorem old_inv : HasSimplicialHomotopyInverse changeOld := by
  let _ := isIso_of_isTerminal oldTerminal oldTerminal' changeOld
  exact iso_inv _

-- Instantiate the original coefficient hypotheses at the two actual attaching labels.
private theorem comparison_inverse : HasSimplicialHomotopyInverse changeAll := by
  let _ : Fibration (cellHomMap p (φ ∘ (𝟙 b : b ⟶ b).obj)) := inferInstanceAs (Fibration (𝟙 T))
  let _ : Fibration (cellHomMap p' ((u.obj ∘ φ) ∘ (𝟙 b : b ⟶ b).obj)) := inferInstanceAs (Fibration q)
  let _ : ((φ ((𝟙 b : b ⟶ b).obj .source)) ⟶[SSet] (φ ((𝟙 b : b ⟶ b).obj .target))).KanComplex :=
    inferInstanceAs T.KanComplex
  let _ : (p.obj (φ ((𝟙 b : b ⟶ b).obj .source)) ⟶[SSet]
    p.obj (φ ((𝟙 b : b ⟶ b).obj .target))).KanComplex := inferInstanceAs T.KanComplex
  let _ : (u.obj (φ ((𝟙 b : b ⟶ b).obj .source)) ⟶[SSet]
    u.obj (φ ((𝟙 b : b ⟶ b).obj .target))).KanComplex := inferInstanceAs J.KanComplex
  let _ : (p'.obj (u.obj (φ ((𝟙 b : b ⟶ b).obj .source))) ⟶[SSet]
    p'.obj (u.obj (φ ((𝟙 b : b ⟶ b).obj .target)))).KanComplex := inferInstanceAs T.KanComplex
  refine walkingTarget_inverse targetSquare h boundary boundary' rfl rfl old_inv inc_inv ?_
  change HasSimplicialHomotopyInverse (targetHomMap targetSquare (φ .source) (φ .target))
  rw [targetHomMap, homMap]
  change HasSimplicialHomotopyInverse ((𝟙 T) ≫ eqToHom _)
  rw [eqToHom_refl, Category.id_comp]
  exact iso_inv _

-- Directly classify the nonconstant isomorphism edge as a strict extension
-- over the target boundary. The lower projection is constant and the old
-- hom remains the initial vertex, as required.
private abbrev edge : I ⟶ J := SSet.yonedaEquiv.symm coherentIso.hom.edge
private theorem edge_left : r ≫ edge = SSet.const coherentIso.x₀ := by
  rw [edge, r, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]
private theorem edge_right : stdSimplex.δ (0 : Fin 2) ≫ edge = SSet.const coherentIso.x₁ := by
  rw [edge, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]
private abbrev iso' := walkingArrowIso (D := c') (u.obj ∘ φ)
private def targetFamily : U ⟶ space (u.obj ∘ φ) := curry' edge ≫ iso'.inv

private theorem old_pre : pre (u.obj ∘ φ) ((𝟙 a) ≫ stage) = pre (u.obj ∘ φ) stage := by
  have e := restriction_congr (Category.id_comp stage) (φ := u.obj ∘ φ)
    (ψ := (u.obj ∘ φ) ∘ stage.obj) rfl rfl
  exact (restriction_rfl _ _).symm.trans (e.trans (restriction_rfl _ _))

private theorem targetConstant_eval : uncurry (constantMap U boundary'.old boundary'.old_obj ≫
    (walkingArrowIso (D := c') ((u.obj ∘ φ) ∘ stage.obj)).hom) = fst O U ≫ SSet.const coherentIso.x₀ := by
  rw [walkingArrowIso_hom]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨z, _⟩
  rfl

private theorem family_old : targetFamily ≫ pre (u.obj ∘ φ) ((𝟙 a) ≫ stage) =
    constantMap U boundary'.old boundary'.old_obj := by
  rw [old_pre]
  apply (cancel_mono (walkingArrowIso (D := c') ((u.obj ∘ φ) ∘ stage.obj)).hom).1
  apply uncurry_injective
  erw [Category.assoc, walkingArrowIso_pre (u.obj ∘ φ) r, targetFamily,
    Category.assoc (curry' edge), iso'.inv_hom_id_assoc, uncurry_pre_app, curry', uncurry_curry,
    rightUnitor_naturality_assoc, edge_left, targetConstant_eval]
  simp only [SSet.comp_const]

private theorem family_lower : targetFamily ≫ post (u.obj ∘ φ) p' = constantMap U boundary'.lower boundary'.lower_obj := by
  apply (cancel_mono (walkingArrowIso (D := c) (p'.obj ∘ (u.obj ∘ φ))).hom).1
  exact (IsTerminal.isTerminalObj (ihom I) _ terminalIsTerminal).hom_ext _ _

private def other : U ⟶ strictExtensionSpace boundary' :=
  strictExtensionOfMap boundary' targetFamily family_old family_lower

private abbrev eval := walkingNewCoordinate (i := 𝟙 b) boundary
private abbrev eval' := walkingNewCoordinate (i := 𝟙 b) boundary'

private theorem other_eval : other ≫ eval' = curry' edge := by
  change other ≫ (strictExtensionForget boundary' ≫ pre (u.obj ∘ φ) (𝟙 b)) ≫
    (walkingArrowIso (D := c') ((u.obj ∘ φ) ∘ (𝟙 b : b ⟶ b).obj)).hom = _
  rw [pre_id, Category.comp_id, ← Category.assoc, other, strictExtensionOfMap_forget]
  change targetFamily ≫ iso'.hom = _
  rw [targetFamily, Category.assoc, Iso.inv_hom_id, Category.comp_id]

-- The original enriched comparison has a homotopy inverse, despite omitting
-- this particular strict extension (which changes to the second vertex).
example : HasSimplicialHomotopyInverse changeAll := comparison_inverse

private theorem missed (z : U ⟶ strictExtensionSpace boundary) : z ≫ changeAll ≠ other := by
  intro equality
  have e := congrArg (· ≫ eval') equality
  rw [Category.assoc, walkingNewCoordinate_target (i := 𝟙 b) targetSquare boundary boundary' rfl rfl,
    other_eval, ← Category.assoc] at e
  change (z ≫ eval) ≫ (ihom I).map inc = curry' edge at e
  rw [show z ≫ eval = curry' (terminal.from I) from
    (IsTerminal.isTerminalObj (ihom I) _ terminalIsTerminal).hom_ext _ _, curry'_ihom_map] at e
  have he := curry'_injective e
  have ends := congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) he
  rw [edge_right] at ends
  simp only [inc, SSet.comp_const] at ends
  exact Bool.false_ne_true (congrArg (fun g : O ⟶ J ↦
    ((g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0).as.down) ends)

-- Both the actual old-leg map and the original powered-target family commute
-- with the comparison.
example : changeAll ≫ stageRestriction stage boundary' = stageRestriction stage boundary ≫ changeOld :=
  stageRestriction_targetMap targetSquare stage boundary boundary' rfl rfl

example (z : U ⟶ strictExtensionSpace boundary) :
    (strictExtensionEquiv boundary' U (z ≫ changeAll)).val.val =
      (strictExtensionEquiv boundary U z).val.val.comp SSet (powerMap U u) :=
  strictTargetMap_family targetSquare boundary boundary' rfl rfl z

private theorem not_fibration_of_missed {X Y P : SSet.{0}} [X.KanComplex] {f : X ⟶ Y}
    (hf : HasSimplicialHomotopyInverse f) (point : P ⟶ Y) (miss : ∀ z : P ⟶ X, z ≫ f ≠ point) :
    ¬ Fibration f := by
  intro hfib
  obtain ⟨t, ⟨H⟩, ⟨H'⟩⟩ := hf
  have allMono := rlp_monomorphisms_of_fibration_of_homotopyInverse f t H H'
  let bot : P.Subcomplex := ⊥
  let sq : CommSq (Subcomplex.isInitialBot.to _) bot.ι f point := ⟨Subsingleton.elim _ _⟩
  let _ := allMono bot.ι (monomorphisms.infer_property bot.ι)
  exact miss sq.lift sq.fac_right

example : ¬ Fibration inc := by
  apply not_fibration_of_missed inc_inv (SSet.const (X := O) coherentIso.x₁)
  intro z equality
  rw [inc, SSet.comp_const] at equality
  exact Bool.false_ne_true (congrArg (fun g : O ⟶ J ↦
    ((g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0).as.down) equality)

example : ¬ Fibration changeAll := by
  let _ : Fibration (cellHomMap p (φ ∘ (𝟙 b : b ⟶ b).obj)) := inferInstanceAs (Fibration (𝟙 T))
  let _ := walkingStage_kan h boundary
  exact not_fibration_of_missed comparison_inverse other missed

end
end LeanFormalizations.Quasicategories.RelativeTargetComparisonTests
