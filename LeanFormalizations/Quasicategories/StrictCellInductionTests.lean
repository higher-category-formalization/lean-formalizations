module

import LeanFormalizations.Quasicategories.StrictCellInduction
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.Data.Nat.Cast.WithTop

open CategoryTheory Limits EnrichedCategory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open HomotopicalAlgebra MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.StrictCellInductionTests

open RightMappingComparison FixedFunctionMappingSpace SimplicialWalkingArrow
open LeanFormalizations.Quasicategories.InverseLimitMatching
attribute [local instance] enrichedFunctorCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev J := WithTop ℕ
private abbrev O := (Δ[0] : SSet.{0})
private abbrev I := (Δ[1] : SSet.{0})
private abbrev A := asSCat O
private abbrev B := asSCat I
private abbrev r : O ⟶ I := stdSimplex.δ 1
private abbrev stage : A ⟶ B := walkingSimplicialArrow.map r

-- The initial successor attaches a walking interval along its first vertex.
-- The positive stages and the genuine limit at infinity retain that category.
private def stages : J → Fin 2
  | none => 1
  | some 0 => 0
  | some (_ + 1) => 1

private theorem stages_eq (j : J) : stages j = if j = 0 then 0 else 1 := by
  rcases j with _ | n
  · rfl
  · cases n <;> rfl

private theorem stages_mono : Monotone stages := by
  intro j k h
  rw [stages_eq, stages_eq]
  by_cases hj : j = 0
  · simp [hj]
  · have hk : k ≠ 0 := fun e ↦ hj (le_antisymm (e ▸ h) bot_le)
    simp [hj, hk]

private abbrev F : J ⥤ SCat.{0} := stages_mono.functor ⋙ ComposableArrows.mk₁ stage

private theorem first_stage : F.obj ⊥ = A := rfl
private theorem top_stage : F.obj ⊤ = B := rfl

-- Every nonminimal limit in WithTop ℕ is the top, and every positive finite
-- value maps identically into that limit. The original predecessor cocone is
-- colimiting by comparing each leg to the stage at 1.
private def topColimit : IsColimit ((Set.principalSegIio (⊤ : J)).cocone F) := by
  let one : Set.Iio (⊤ : J) := ⟨(1 : ℕ), WithTop.coe_lt_top 1⟩
  refine { desc := fun s ↦ s.ι.app one, fac := ?_, uniq := ?_ }
  · intro s k
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (show k.val < ⊤ from k.property))
    have hk : k.val = (n : J) := hn.symm
    obtain ⟨k₀, hk₀⟩ := k
    dsimp at hk
    subst k₀
    cases n with
    | zero =>
      let a : (⟨(0 : ℕ), hk₀⟩ : Set.Iio (⊤ : J)) ⟶ one := homOfLE (show (0 : J) ≤ 1 from bot_le)
      exact s.w a
    | succ n =>
      let a : one ⟶ (⟨(n + 1 : ℕ), hk₀⟩ : Set.Iio (⊤ : J)) := homOfLE (by simp [one])
      have he := s.w a
      change 𝟙 B ≫ s.ι.app ⟨(n + 1 : ℕ), hk₀⟩ = s.ι.app one at he
      change 𝟙 B ≫ s.ι.app one = s.ι.app ⟨(n + 1 : ℕ), hk₀⟩
      rw [Category.id_comp] at he ⊢
      exact he.symm
  · intro s m hm
    have he := hm one
    change 𝟙 B ≫ m = s.ι.app one at he
    rwa [Category.id_comp] at he

private instance : F.IsWellOrderContinuous where
  nonempty_isColimit j hj := by
    have e : j = ⊤ := by
      rcases j with _ | n
      · rfl
      · exact (Order.not_isSuccLimit_of_isSuccArchimedean (WithTop.isSuccLimit_coe_iff.mp hj)).elim
    subst j
    exact ⟨topColimit⟩

private theorem identityCell {x y : Fin 2} (hx : x = 1) (hy : y = 1) (m : x ⟶ y) :
    IsWalkingArrowAttachment ((ComposableArrows.mk₁ stage).map m) := by
  subst x
  subst y
  rw [show m = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
  exact ⟨I, I, 𝟙 I, 𝟙 B, 𝟙 B, inferInstance,
      by rw [CategoryTheory.Functor.map_id]; exact IsPushout.of_id_snd⟩

private theorem hCell (j : J) (hj : ¬ IsMax j) :
    IsWalkingArrowAttachment (F.map (homOfLE (Order.le_succ j))) := by
  have hn : j ≠ ⊤ := fun e ↦ hj (e ▸ isMax_top)
  obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.mp hn
  cases n with
  | zero =>
    change IsWalkingArrowAttachment stage
    exact ⟨O, I, r, 𝟙 A, 𝟙 B, inferInstance, IsPushout.of_id_snd⟩
  | succ n =>
    have hs : stages (Order.succ ((n.succ : ℕ) : J)) = 1 :=
      (congrArg stages (WithTop.succ_coe (a := n.succ))).trans rfl
    exact identityCell rfl hs (stages_mono.functor.map (homOfLE (Order.le_succ ((n.succ : ℕ) : J))))


-- Upper comparison by the constant first vertex of the walking isomorphism.
-- Both lower targets have terminal homs, and the lower comparison is the
-- identity. The nonconstant target forward hom is a Kan complex.
open EnrichedColimitObjects
private abbrev T := 𝟙_ SSet.{0}
private abbrev Y := coherentIso.{0}
private abbrev C := asSCat T
private abbrev C' := asSCat Y
private abbrev D := SimplicialCategoryGenerators.unitHoms Unit
private abbrev inc : T ⟶ Y := SSet.const coherentIso.x₀
private abbrev u : C ⟶ C' := walkingSimplicialArrow.map inc
private abbrev p : C ⟶ D := toCodiscrete (fun _ ↦ ())
private abbrev p' : C' ⟶ D := toCodiscrete (fun _ ↦ ())
private theorem targetSquare : CommSq p u (𝟙 D) p' := ⟨codiscrete_hom_ext rfl⟩

private theorem T_kan : T.KanComplex :=
  (isFibrant_iff_of_isTerminal (𝟙 T) isTerminalTensorUnit).2 inferInstance
private theorem Y_kan : Y.KanComplex := (isFibrant_iff Y).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
  (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))
private theorem empty_kan : ((⊥ : T.Subcomplex) : SSet.{0}).KanComplex := by
  apply (isFibrant_iff _).2
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro X Z f hf
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  constructor
  intro a b sq
  obtain ⟨j, hj⟩ := exists_ne i
  exact (yonedaEquiv (horn.ι i j hj ≫ a)).property.elim

private theorem walkingKan {K : SSet.{0}} (hK : K.KanComplex) (x y : asSCat K) : (x ⟶[SSet] y).KanComplex := by
  cases x <;> cases y <;> first | exact T_kan | exact hK | exact empty_kan

private theorem identity_inverse {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] : HasSimplicialHomotopyInverse f :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms f (rlp_of_isIso _ _)
private theorem inc_inverse : HasSimplicialHomotopyInverse inc := by
  let _ := T_kan
  let _ := Y_kan
  exact homotopyInverse_of_terminal_comparison inc (by
    let e : T ≅ ⊤_ SSet.{0} := isTerminalTensorUnit.uniqueUpToIso terminalIsTerminal
    rw [show terminal.from T = e.hom from terminal.hom_ext _ _]
    exact identity_inverse _) <|
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ coherentIso.rlp_terminal_from

private theorem upperInverse (x y : C) : HasSimplicialHomotopyInverse (u.map x y) := by
  cases x <;> cases y <;> first | exact inc_inverse | exact identity_inverse (𝟙 _)

private theorem localData : RelativeBoundaryDiagram.LocalKanComparison targetSquare where
  sourceKan := walkingKan T_kan
  targetKan := walkingKan Y_kan
  lowerKan _ _ := T_kan
  lowerTargetKan _ _ := T_kan
  sourceFibration x y := (isFibrant_iff_of_isTerminal (p.map x y) isTerminalTensorUnit).1 (walkingKan T_kan x y)
  targetFibration x y := (isFibrant_iff_of_isTerminal (p'.map x y) isTerminalTensorUnit).1 (walkingKan Y_kan x y)
  upperInverse := upperInverse
  lowerInverse x y := by
    let m : T ⟶ T := targetHomMap targetSquare x y
    let _ : IsIso m := isIso_of_isTerminal isTerminalTensorUnit isTerminalTensorUnit m
    exact identity_inverse m

private abbrev globalCocone := coconeOfDiagramTerminal isTerminalTop F
private abbrev hc := colimitOfDiagramTerminal isTerminalTop F
private abbrev globalSource : A ⟶ B := globalCocone.ι.app ⊥
private def source : (Functor.const J).obj A ⟶ F where
  app j := F.map (homOfLE (show (⊥ : J) ≤ j from bot_le))
  naturality {j k} a := by
    change 𝟙 A ≫ F.map (homOfLE (show (⊥ : J) ≤ k from bot_le)) = _
    rw [Category.id_comp, ← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _)
private theorem source_global (j : J) : source.app j ≫ globalCocone.ι.app j = globalSource :=
  globalCocone.w (homOfLE (show (⊥ : J) ≤ j from bot_le))

private abbrev φ : B → C := (walkingSimplicialArrow.map (toUnit I)).obj
private abbrev lower : B ⟶ D := toCodiscrete (fun _ ↦ ())
private def boundary : RelativeBoundary globalSource p φ where
  old := walkingSimplicialArrow.map (toUnit O)
  lower := lower
  old_obj := by funext x; cases x <;> rfl
  lower_obj := rfl

private def data : RelativeBoundaryDiagram F A p where
  source := source
  labels := colimitLabels globalCocone φ
  labels_comp := colimitLabels_comp globalCocone φ
  old := boundary.old
  old_obj j := boundary.old_obj.trans (congrArg (fun q : A ⟶ B ↦ φ ∘ q.obj) (source_global j).symm)
  lower := globalCocone.ι ≫ (Functor.const J).map lower
  lower_obj j := congrArg (· ∘ (globalCocone.ι.app j).obj) boundary.lower_obj

private theorem compatible : data.CompatibleCocone globalCocone boundary where
  source := source_global
  labels _ := rfl
  old := rfl
  lower _ := rfl

private instance : IsIso (data.source.app ⊥) := by
  change IsIso (F.map (homOfLE (show (⊥ : J) ≤ ⊥ from bot_le)))
  rw [show (homOfLE (show (⊥ : J) ≤ ⊥ from bot_le)) = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
  infer_instance
private theorem hbot : data.old ≫ p = data.source.app ⊥ ≫ data.lower.app ⊥ := codiscrete_hom_ext rfl

-- The induction includes the original matching fibration and homotopy
-- comparison at the genuine limit, as well as the nonidentity successor.
example : data.StageComparison targetSquare (⊤ : J) :=
  data.wellOrderedComparison targetSquare hbot hCell localData ⊤
example : data.StageComparison targetSquare (1 : J) :=
  data.wellOrderedComparison targetSquare hbot hCell localData 1

private abbrev boundary' := targetBoundary targetSquare boundary
private abbrev actualMap := strictTargetMap targetSquare boundary boundary' rfl rfl

example : HasSimplicialHomotopyInverse actualMap :=
  data.wellOrderedGlobalComparison targetSquare hbot hCell localData hc compatible


example : IsIso (matchingMap data.inverseDiagram (⊤ : J)) :=
  data.matchingMap_isIso_at_limit ⊤ (WithTop.isSuccLimit_top (α := ℕ))

example : (data.extensionLimitIso compatible hc).hom ≫ limit.π data.inverseDiagram (op (⊤ : J)) =
    data.coneLeg compatible ⊤ := data.extensionLimitIso_hom_π compatible hc _

example : actualMap ≫ ((data.targetDiagram targetSquare).extensionLimitIso
    (compatible.target data targetSquare) hc).hom =
    (data.extensionLimitIso compatible hc).hom ≫ limMap (data.inverseTargetMap targetSquare) :=
  data.extensionLimitIso_target compatible targetSquare hc

-- The actual target has a chosen strict extension using the nonconstant
-- walking-isomorphism edge, extending the old initial vertex. Transfer its
-- existence through the proof of the global strict extension comparison.
private abbrev edge : I ⟶ Y := SSet.yonedaEquiv.symm coherentIso.hom.edge
private theorem edge_left : r ≫ edge = SSet.const coherentIso.x₀ := by
  rw [edge, r, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]
private abbrev iso' := walkingArrowIso (D := C') (u.obj ∘ φ)
private def chosenMap : T ⟶ space (u.obj ∘ φ) := curry' edge ≫ iso'.inv

private theorem constant_onHom {A₀ C₀ : SCat.{0}} {φ₀ : A₀ → C₀} (a : A₀ ⟶ C₀)
    (hφ : a.obj = φ₀) (x y : A₀) (P : SSet.{0}) :
    uncurry (constantMap P a hφ ≫ onHom φ₀ x y) =
      fst (x ⟶[SSet] y) P ≫ homMap a (congrFun hφ x) (congrFun hφ y) := by
  subst φ₀
  rw [homMap, eqToHom_refl, Category.comp_id]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨z, t⟩
  rfl

private theorem chosenConstant_eval : uncurry (constantMap T boundary'.old boundary'.old_obj ≫
    (walkingArrowIso (D := C') ((u.obj ∘ φ) ∘ stage.obj)).hom) = fst O T ≫ SSet.const coherentIso.x₀ := by
  rw [walkingArrowIso_hom]
  refine (constant_onHom boundary'.old boundary'.old_obj .source .target T).trans ?_
  rw [homMap]
  change fst O T ≫ ((toUnit O ≫ inc) ≫ eqToHom _) = _
  rw [eqToHom_refl, Category.comp_id]
  simp only [inc, SSet.comp_const]

private theorem chosen_old : chosenMap ≫ pre (u.obj ∘ φ) globalSource =
    constantMap T boundary'.old boundary'.old_obj := by
  change chosenMap ≫ pre (u.obj ∘ φ) stage = _
  apply (cancel_mono (walkingArrowIso (D := C') ((u.obj ∘ φ) ∘ stage.obj)).hom).1
  apply uncurry_injective
  erw [Category.assoc, walkingArrowIso_pre (u.obj ∘ φ) r, chosenMap,
    Category.assoc (curry' edge), iso'.inv_hom_id_assoc, uncurry_pre_app, curry', uncurry_curry,
    rightUnitor_naturality_assoc, edge_left, chosenConstant_eval]
  simp only [SSet.comp_const]

private theorem chosen_lower : chosenMap ≫ post (u.obj ∘ φ) p' = constantMap T boundary'.lower boundary'.lower_obj := by
  apply (cancel_mono (walkingArrowIso (D := D) (p'.obj ∘ (u.obj ∘ φ))).hom).1
  exact (IsTerminal.isTerminalObj (ihom I) _ isTerminalTensorUnit).hom_ext _ _

private def chosen : StrictFamily boundary' T :=
  strictExtensionEquiv boundary' T (strictExtensionOfMap boundary' chosenMap chosen_old chosen_lower)

example : Nonempty (StrictFamily boundary T) :=
  data.wellOrderedGlobal_existsFamily targetSquare hbot hCell localData hc compatible chosen

example : ∃ H : Fixed φ T, globalSource.comp SSet H.val = boundary.old.comp SSet (constantPower T C) ∧
    H.val.comp SSet (powerMap T p) = boundary.lower.comp SSet (constantPower T D) := by
  obtain ⟨H⟩ := data.wellOrderedGlobal_existsFamily targetSquare hbot hCell localData hc compatible chosen
  exact ⟨H.val, H.property⟩

end
end LeanFormalizations.Quasicategories.StrictCellInductionTests
