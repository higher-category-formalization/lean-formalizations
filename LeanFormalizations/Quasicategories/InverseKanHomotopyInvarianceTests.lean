module

import LeanFormalizations.Quasicategories.InverseKanHomotopyInvariance
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.Data.Nat.Cast.WithTop

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories.InverseLimitMatching
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private theorem coherentIso_x₀_ne_x₁ : coherentIso.x₀.{0} ≠ coherentIso.x₁ :=
  fun h ↦ Bool.false_ne_true (congrArg (fun x : ComposableArrows WalkingIso.{0} 0 ↦
    WalkingIso.equivBool (x.obj 0)) h)

-- The largest index has all finite indices as strict predecessors.
private abbrev J := WithTop ℕ
private abbrev Y : SSet.{0} := coherentIso
private abbrev O : SSet.{0} := Δ[0]
private abbrev F : Jᵒᵖ ⥤ SSet.{0} := (Functor.const _).obj Y
private abbrev G : Jᵒᵖ ⥤ SSet.{0} := (Functor.const _).obj O
private abbrev collapse : Y ⟶ O := stdSimplex.isTerminalObj₀.from _
private def η : F ⟶ G where
  app _ := collapse
  naturality _ _ _ := by simp

private theorem Y_kan : Y.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))

private theorem collapse_inverse : HasSimplicialHomotopyInverse collapse := by
  let e := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀.{0}
  have he : collapse = terminal.from Y ≫ e.hom := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [he]
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    ((monomorphisms SSet.{0}).rlp.comp_mem _ _ coherentIso.rlp_terminal_from
      ((monomorphisms SSet.{0}).rlp.of_isIso e.hom))

set_option backward.isDefEq.respectTransparency false in
/-- The actual matching object of a constant Kan diagram over this order is
terminal at zero, and its matching map is an isomorphism at every positive index,
including infinity. -/
private theorem constant_matching_fibration (X : SSet.{0}) [X.KanComplex] (j : J) :
    Fibration (matchingMap ((Functor.const Jᵒᵖ).obj X) j) := by
  let D := (Functor.const Jᵒᵖ).obj X
  by_cases hj : j = ⊥
  · subst j
    let : IsEmpty ((Set.Iio (⊥ : J))ᵒᵖ) :=
      ⟨fun k ↦ (not_lt_bot (show k.unop.val < (⊥ : J) from k.unop.property)).elim⟩
    let ht := (isLimitEquivIsTerminalOfIsEmpty SSet.{0} (limit.cone (restrict D (Set.Iio ⊥)))).1
      (limit.isLimit (restrict D (Set.Iio ⊥)))
    exact (isFibrant_iff_of_isTerminal (matchingMap D ⊥) ht).1 (show X.KanComplex from inferInstance)
  · let k₀ : Set.Iio j := ⟨⊥, bot_lt_iff_ne_bot.mpr hj⟩
    let r : matchingObject D j ⟶ X := limit.π (restrict D (Set.Iio j)) (op k₀)
    have h₀ : matchingMap D j ≫ r = 𝟙 _ := by
      change matchingMap D j ≫ limit.π (restrict D (Set.Iio j)) (op k₀) = _
      rw [matchingMap_π]
      rfl
    have h₁ : r ≫ matchingMap D j = 𝟙 _ := by
      apply limit.hom_ext
      intro k
      rw [Category.assoc, matchingMap_π, Category.id_comp]
      change r ≫ 𝟙 X = limit.π (restrict D (Set.Iio j)) k
      rw [Category.comp_id]
      let m : k ⟶ op k₀ := (homOfLE (show k₀ ≤ k.unop from (show (⊥ : J) ≤ k.unop.val from bot_le))).op
      have he := limit.w (restrict D (Set.Iio j)) m
      change limit.π (restrict D (Set.Iio j)) k ≫ 𝟙 X = r at he
      exact ((Category.comp_id (limit.π (restrict D (Set.Iio j)) k)).symm.trans he).symm
    let : IsIso (matchingMap D j) := ⟨⟨r, h₀, h₁⟩⟩
    exact inferInstanceAs (Fibration (matchingMap D j))

private theorem F_kan (j : J) : (F.obj (op j)).KanComplex := Y_kan
private theorem G_kan (j : J) : (G.obj (op j)).KanComplex := kanComplex_standardPoint
private theorem F_matching (j : J) : Fibration (matchingMap F j) := by
  let := Y_kan
  exact constant_matching_fibration Y j
private theorem G_matching (j : J) : Fibration (matchingMap G j) := by
  let := kanComplex_standardPoint.{0}
  exact constant_matching_fibration O j
private theorem η_inverse (j : J) : HasSimplicialHomotopyInverse (η.app (op j)) := collapse_inverse

-- The components collapse two distinct original vertices to the same vertex.
example : ∃ x y : (F.obj (op (⊤ : J))) _⦋0⦌,
    x ≠ y ∧ (η.app (op ⊤)).app _ x = (η.app (op ⊤)).app _ y := by
  refine ⟨coherentIso.x₀, coherentIso.x₁, coherentIso_x₀_ne_x₁, ?_⟩
  change collapse.app _ coherentIso.x₀ = collapse.app _ coherentIso.x₁
  apply stdSimplex.obj₀Equiv.injective
  exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm

-- The actual matching object at infinity is an inverse limit over all finite stages.
example : HasSimplicialHomotopyInverse (limMap (restrictMap η (Set.Iio (⊤ : J)))) :=
  hasSimplicialHomotopyInverse_limMap_of_inverseKanDiagrams_on_lowerSet η (isLowerSet_Iio _)
    (fun j _ ↦ F_kan j) (fun j _ ↦ G_kan j) (fun j _ ↦ F_matching j) (fun j _ ↦ G_matching j)
    (fun j _ ↦ η_inverse j)

-- The actual full diagram, including its limit index, and the empty diagram both work.
example : HasSimplicialHomotopyInverse (limMap (restrictMap η (Set.univ : Set J))) :=
  hasSimplicialHomotopyInverse_limMap_of_inverseKanDiagrams η F_kan G_kan F_matching G_matching η_inverse
    isLowerSet_univ

example : (limit (restrict F (∅ : Set J))).KanComplex :=
  kanComplex_limit_of_matchingFibrations F isLowerSet_empty (fun _ h ↦ h.elim)

section LocalHypotheses

-- A genuinely proper infinite lower subset: the point diagram at each finite
-- stage, but the empty simplicial set at the greatest index. Its comparison
-- to the point diagram is not homotopy invertible at that greatest index.
private def droppedObj (j : Jᵒᵖ) : SSet.{0} := if j.unop = ⊤ then ⊥_ SSet.{0} else O

private def droppedInitial (j : Jᵒᵖ) (h : j.unop = ⊤) : IsInitial (droppedObj j) :=
  initialIsInitial.ofIso (eqToIso (by simp [droppedObj, h])).symm

private def droppedTerminal (j : Jᵒᵖ) (h : j.unop ≠ ⊤) : IsTerminal (droppedObj j) :=
  stdSimplex.isTerminalObj₀.ofIso (eqToIso (by simp [droppedObj, h])).symm

private theorem lower_ne_top {j k : Jᵒᵖ} (a : j ⟶ k) (hj : j.unop ≠ ⊤) : k.unop ≠ ⊤ := by
  intro hk
  exact hj (top_le_iff.mp (hk ▸ leOfHom a.unop))

private def dropped : Jᵒᵖ ⥤ SSet.{0} where
  obj := droppedObj
  map {j k} a := by
    by_cases hj : j.unop = ⊤
    · exact (droppedInitial j hj).to _
    · exact (droppedTerminal k (lower_ne_top a hj)).from _
  map_id j := by
    by_cases hj : j.unop = ⊤
    · exact (droppedInitial j hj).hom_ext _ _
    · exact (droppedTerminal j hj).hom_ext _ _
  map_comp {j k l} a b := by
    by_cases hj : j.unop = ⊤
    · exact (droppedInitial j hj).hom_ext _ _
    · exact (droppedTerminal l (lower_ne_top (a ≫ b) hj)).hom_ext _ _

private def dropComparison : dropped ⟶ G where
  app j := stdSimplex.isTerminalObj₀.from (dropped.obj j)
  naturality _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem dropped_kan (j : J) (hj : j ≠ ⊤) : (dropped.obj (op j)).KanComplex := by
  apply (isFibrant_iff _).2
  let : IsIso (terminal.from (dropped.obj (op j))) :=
    isIso_of_isTerminal (droppedTerminal (op j) hj) terminalIsTerminal _
  infer_instance

private def droppedMatchingTerminal (j : J) : IsTerminal (matchingObject dropped j) := by
  let D := restrict dropped (Set.Iio j)
  let stageTerminal (k : (Set.Iio j)ᵒᵖ) : IsTerminal (D.obj k) :=
    droppedTerminal (op k.unop.val) (ne_of_lt (lt_of_lt_of_le k.unop.property le_top))
  refine IsTerminal.ofUniqueHom (fun X ↦ limit.lift D (Cone.mk (F := D) X {
    app k := (stageTerminal k).from X
    naturality _ k _ := (stageTerminal k).hom_ext _ _ })) (fun X f ↦ ?_)
  apply limit.hom_ext
  intro k
  exact (stageTerminal k).hom_ext _ _

private theorem dropped_matching (j : J) (hj : j ≠ ⊤) : Fibration (matchingMap dropped j) := by
  let : IsIso (matchingMap dropped j) :=
    isIso_of_isTerminal (droppedTerminal (op j) hj) (droppedMatchingTerminal j) _
  infer_instance

private theorem dropped_inverse (j : J) (hj : j ≠ ⊤) : HasSimplicialHomotopyInverse (dropComparison.app (op j)) := by
  let : IsIso (dropComparison.app (op j)) :=
    isIso_of_isTerminal (droppedTerminal (op j) hj) stdSimplex.isTerminalObj₀ _
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _)

example : HasSimplicialHomotopyInverse (limMap (restrictMap dropComparison (Set.Iio (⊤ : J)))) :=
  hasSimplicialHomotopyInverse_limMap_of_inverseKanDiagrams_on_lowerSet dropComparison (isLowerSet_Iio _)
    (fun j hj ↦ dropped_kan j (ne_of_lt hj)) (fun j _ ↦ G_kan j)
    (fun j hj ↦ dropped_matching j (ne_of_lt hj)) (fun j _ ↦ G_matching j)
    (fun j hj ↦ dropped_inverse j (ne_of_lt hj))

-- The hypotheses cannot be supplied on the full diagram: no inverse at the
-- greatest index can send the point to the empty simplicial set.
example : ¬ HasSimplicialHomotopyInverse (dropComparison.app (op (⊤ : J))) := by
  rintro ⟨t, _⟩
  let m : O ⟶ (⊥ : O.Subcomplex) := t ≫ (droppedInitial (op (⊤ : J)) rfl).to _
  exact (m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).property

end LocalHypotheses

example : List Lean.Name := [``arrowDiagram, ``pathDiagram, ``pathSource, ``pathTarget,
  ``pathInclusion, ``pathInclusion_source, ``pathInclusion_target, ``matchingSquare,
  ``matchingPathIso, ``matchingPathIso_inv_source, ``matchingPathIso_inv_target,
  ``matchingMap_pathDiagram, ``pathSource_relative_rlp, ``pathTarget_relative_fibration,
  ``pathTarget_relative_rlp, ``hasSimplicialHomotopyInverse_limMap_of_inverseKanDiagrams,
  ``pathTarget_relative_rlp_on_lowerSet, ``hasSimplicialHomotopyInverse_limMap_of_inverseKanDiagrams_on_lowerSet,
  ``kanComplex_limit_of_matchingFibrations]
