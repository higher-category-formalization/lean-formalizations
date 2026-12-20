module

import LeanFormalizations.Quasicategories.KanCellSuccessor
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.KanCellSuccessorTests

open KanGeneratorSquare KanCellSuccessor
noncomputable section

private abbrev T := ⊤_ SSet.{0}
private abbrev J := coherentIso.{0}
private abbrev U := 𝟙_ SSet.{0}
private abbrev j : T ⟶ J := SSet.const coherentIso.x₀
private abbrev q : J ⟶ T := terminal.from _
private theorem w : CommSq (𝟙 T) j (𝟙 T) q := ⟨terminal.hom_ext _ _⟩
private abbrev A := (Δ[0] : SSet.{0})
private abbrev B := (Δ[1] : SSet.{0})
private abbrev i : A ⟶ B := stdSimplex.δ 1
private abbrev edge : B ⟶ J := SSet.yonedaEquiv.symm coherentIso.hom.edge
private instance : Fibration q := (modelCategoryQuillen.fibration_iff _).2
  (antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from)
private instance : J.KanComplex := (isFibrant_iff J).2 (inferInstance : Fibration q)
private instance : T.KanComplex := by
  apply (isFibrant_iff _).2
  rw [show terminal.from T = 𝟙 T from terminal.hom_ext _ _]; infer_instance

private instance : U.KanComplex := by
  apply (isFibrant_iff _).2
  let e : U ≅ T := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso terminalIsTerminal
  rw [show terminal.from U = e.hom from terminal.hom_ext _ _]; infer_instance

private theorem iso_inv {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] : HasSimplicialHomotopyInverse f :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms f (rlp_of_isIso _ _)

private theorem j_inv : HasSimplicialHomotopyInverse j := homotopyInverse_of_terminal_comparison j
  (by rw [show terminal.from T = 𝟙 T from terminal.hom_ext _ _]; exact iso_inv _) <|
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ coherentIso.rlp_terminal_from

private abbrev a : U ⟶ matching i (𝟙 T) := curry' (terminal.from B) ≫ comparison i (𝟙 T)
private abbrev a' : U ⟶ matching i q := a ≫ vertical i w
private theorem compat : a ≫ vertical i w = 𝟙 U ≫ a' := (Category.id_comp a').symm
private abbrev move := KanCellSuccessor.map i (𝟙 T) a w a' (𝟙 U) compat

private theorem edge_left : i ≫ edge = SSet.const coherentIso.x₀ := by
  rw [edge, i, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]
private theorem edge_right : stdSimplex.δ (0 : Fin 2) ≫ edge = SSet.const coherentIso.x₁ := by
  rw [edge, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]

-- The nonconstant isomorphism edge extends the chosen old vertex and projects
-- to the prescribed lower map. It is invisible from the constant source.
private theorem edge_compatible : curry' edge ≫ comparison i q = 𝟙 U ≫ a' := by
  rw [Category.id_comp]
  change _ = (curry' (terminal.from B) ≫ comparison i (𝟙 T)) ≫ vertical i w
  rw [Category.assoc, (square i w).w, ← Category.assoc, curry'_ihom_map]
  apply pullback.hom_ext
  · simp only [Category.assoc, comparison_fst, curry', curry_pre_app, rightUnitor_naturality_assoc,
      edge_left, j, SSet.comp_const]
  · exact (IsTerminal.isTerminalObj (ihom B) _ terminalIsTerminal).hom_ext _ _

private def other : U ⟶ space i q a' := pullback.lift (curry' edge) (𝟙 U) edge_compatible

private theorem missed (z : U ⟶ space i (𝟙 T) a) : z ≫ move ≠ other := by
  intro h
  have e := congrArg (· ≫ pullback.fst (comparison i q) a') h
  rw [Category.assoc, map_fst, other, pullback.lift_fst, ← Category.assoc] at e
  rw [show z ≫ pullback.fst (comparison i (𝟙 T)) a = curry' (terminal.from B) from
    (IsTerminal.isTerminalObj (ihom B) _ terminalIsTerminal).hom_ext _ _, curry'_ihom_map] at e
  have he := curry'_injective e
  have ends := congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) he
  rw [edge_right] at ends
  simp only [j, SSet.comp_const] at ends
  exact Bool.false_ne_true (congrArg (fun g : A ⟶ J ↦
    ((g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0).as.down) ends)

private theorem not_fibration_if_missed {E R P : SSet.{0}} [E.KanComplex] {f : E ⟶ R}
    (h : HasSimplicialHomotopyInverse f) (b : P ⟶ R) (omitPoint : ∀ z : P ⟶ E, z ≫ f ≠ b) :
    ¬ Fibration f := by
  intro hf
  obtain ⟨r, ⟨H⟩, ⟨H'⟩⟩ := h
  have allMono := rlp_monomorphisms_of_fibration_of_homotopyInverse f r H H'
  let bot : P.Subcomplex := ⊥
  let sq : CommSq (Subcomplex.isInitialBot.to _) bot.ι f b := ⟨Subsingleton.elim _ _⟩
  let := allMono bot.ι (monomorphisms.infer_property bot.ι)
  exact omitPoint sq.lift sq.fac_right

example : ¬ Fibration j ∧ HasSimplicialHomotopyInverse move ∧ ¬ Fibration move := by
  have hv := map_inverse i (𝟙 T) a w a' (𝟙 U) compat (iso_inv _) j_inv (iso_inv _)
  let := space_kan i (𝟙 T) a
  refine ⟨not_fibration_if_missed j_inv (SSet.const (X := A) coherentIso.x₁) ?_, hv,
    not_fibration_if_missed hv other missed⟩
  intro z h
  rw [j, SSet.comp_const] at h
  exact Bool.false_ne_true (congrArg (fun g : A ⟶ J ↦
    ((g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0).as.down) h)

section Varying

-- The lower map and the boundary both vary with the old Boolean parameter.
private abbrev disc (S : Type) : SSet.{0} := (Functor.const _).obj S
private abbrev dm {S T : Type} (f : S → T) : disc S ⟶ disc T := (Functor.const _).map (TypeCat.ofHom f)
private abbrev face : disc Unit ⟶ disc Bool := dm fun _ ↦ false
private abbrev proj : disc (Bool × Bool) ⟶ disc Bool := dm Prod.snd
private def table (f : Bool × Bool → Bool × Bool) : disc Bool ⊗ disc Bool ⟶ disc (Bool × Bool) where
  app _ := TypeCat.ofHom f
  naturality _ _ _ := rfl
private abbrev honest := table fun (l, o) ↦ (o, l && o)
private abbrev dataMap := curry honest ≫ comparison face proj
private abbrev wrongOld := table fun (l, o) ↦ (!o, l && o)
private abbrev wrongLower := table fun (_, o) ↦ (o, false)

private theorem boundaryData : uncurry (𝟙 _ ≫ dataMap ≫ pullback.fst _ _) = face ▷ disc Bool ≫ honest := by
  rw [Category.id_comp, dataMap, Category.assoc, comparison_fst, uncurry_pre_app, uncurry_curry]
private theorem lowerData : uncurry (𝟙 _ ≫ dataMap ≫ pullback.snd _ _) = honest ≫ proj := by
  rw [Category.id_comp, dataMap, Category.assoc, comparison_snd, uncurry_natural_right, uncurry_curry]

private def chosen : disc Bool ⟶ space face proj dataMap :=
  (familyEquiv face proj dataMap _).symm ⟨𝟙 _, honest, boundaryData.symm, lowerData.symm⟩

example : (familyEquiv face proj dataMap _ chosen).old = 𝟙 _ ∧
    (familyEquiv face proj dataMap _ chosen).cell = honest := by
  simp only [chosen, Equiv.apply_symm_apply, and_self]

-- Each wrong choice satisfies precisely the other triangle over the same old family.
example : wrongOld ≫ proj = honest ≫ proj ∧ face ▷ disc Bool ≫ wrongLower = face ▷ disc Bool ≫ honest ∧
    ¬ ∃ z : disc Bool ⟶ space face proj dataMap, (familyEquiv face proj dataMap _ z).old = 𝟙 _ ∧
      ((familyEquiv face proj dataMap _ z).cell = wrongOld ∨ (familyEquiv face proj dataMap _ z).cell = wrongLower) := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨z, ho, hb | hl⟩
  · have h := (familyEquiv face proj dataMap _ z).boundary
    rw [ho, boundaryData, hb] at h
    exact (by decide : true ≠ false) (congrArg (fun m : disc Unit ⊗ disc Bool ⟶ disc (Bool × Bool) ↦
      (m.app (op ⦋0⦌) ((), false)).1) h)
  · have h := (familyEquiv face proj dataMap _ z).lower
    rw [ho, lowerData, hl] at h
    exact Bool.false_ne_true (congrArg (fun m : disc Bool ⊗ disc Bool ⟶ disc Bool ↦
      m.app (op ⦋0⦌) (true, true)) h)

end Varying

end
end LeanFormalizations.Quasicategories.KanCellSuccessorTests
