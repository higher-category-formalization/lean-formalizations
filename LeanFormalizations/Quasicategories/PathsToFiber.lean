module

public import LeanFormalizations.Quasicategories.ContractibleLegPaths

/-!
# Paths to a specified fiber

For p : A → M and μ in M, the homotopy fiber of the inclusion of the
strict fiber at μ over a in A consists of paths starting at a and ending
in that fiber. When p is a Kan fibration, projection to paths p(a) → μ
lifts against every monomorphism. If A is also contractible Kan, endpoint
evaluation gives a comparison with the strict fiber itself.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe v

namespace LeanFormalizations.Quasicategories.PathsToFiber

open ContractibleLegPaths

noncomputable section

variable {A M B N : SSet.{v}} (p : A ⟶ M) (μ : M _⦋0⦌) (a : A _⦋0⦌)

abbrev fiber := pullback p (pt μ)
abbrev incl := pullback.fst p (pt μ)

/-- A path from a whose target lies over μ. -/
abbrev obj := lifts p (𝟙 M) a μ

abbrev path : obj p μ a ⟶ fixedSourceArrows a := lifted p (𝟙 M) a μ

/-- The entire target point, taken in the strict fiber. -/
def eval : obj p μ a ⟶ fiber p μ :=
  pullback.map _ _ _ _ (fixedSourceArrowsTarget a) (𝟙 _) (𝟙 M)
    (Category.comp_id _) (by simp)

/-- Apply p to the entire path, including its endpoint identifications. -/
abbrev project : obj p μ a ⟶ cylinderMappingFiber (p.app _ a) μ :=
  toPath p (𝟙 M) a μ

@[reassoc] theorem eval_incl :
    eval p μ a ≫ incl p μ = path p μ a ≫ fixedSourceArrowsTarget a :=
  pullback.lift_fst _ _ _

/-- This is the actual path pullback for the homotopy fiber of the inclusion. -/
theorem square :
    IsPullback (path p μ a) (eval p μ a) (fixedSourceArrowsTarget a) (incl p μ) := by
  have h : IsPullback (path p μ a) (eval p μ a ≫ pullback.snd p (pt μ))
      (fixedSourceArrowsTarget a ≫ p) (pt μ) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (eval p μ a ≫ _)
      (pullback.snd (fixedSourceArrowsTarget a ≫ p) (pt μ))]
    exact IsPullback.of_hasPullback _ _
  exact h.of_bot (eval_incl p μ a).symm (IsPullback.of_hasPullback _ _)

theorem project_val {T : SSet.{v}} (u : T ⟶ obj p μ a) :
    (cylinderMappingFiberHomEquiv _ _ (u ≫ project p μ a)).val =
      (fixedSourceArrowsHomEquiv a (u ≫ path p μ a)).val ≫ p :=
  toPath_val p (𝟙 M) a μ u

theorem trivial_project [Fibration p] :
    (monomorphisms SSet.{v}).rlp (project p μ a) :=
  rlp_toPath p (𝟙 M) a μ

theorem inverse_project [Fibration p] : HasSimplicialHomotopyInverse (project p μ a) :=
  inverse_toPath p (𝟙 M) a μ

local instance : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint

theorem kan [Fibration p] [A.KanComplex] : (obj p μ a).KanComplex :=
  kan_lifts p (𝟙 M) a μ

theorem kan_fiber [Fibration p] : (fiber p μ).KanComplex := by
  let := kanFibration_pullback_snd p (pt μ)
  exact isFibrant_of_fibration (pullback.snd p (pt μ))

theorem inverse_eval [Fibration p] [A.KanComplex] [M.KanComplex]
    (ha : HasSimplicialHomotopyInverse (terminal.from A)) :
    HasSimplicialHomotopyInverse (eval p μ a) := by
  let := pullback_fibration_of_fixedSourceTarget a
  let : (fixedSourceArrows a).KanComplex := isFibrant_of_fibration (fixedSourceArrowsTarget a)
  have h := homotopyInverse_of_terminal_comparison (fixedSourceArrowsTarget a)
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (rlp_monomorphisms_fixedSourceArrows_terminal a)) ha
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (p := fixedSourceArrowsTarget a ≫ p) (p' := p) (t := pt μ) (t' := pt μ)
    (𝟙 _) (fixedSourceArrowsTarget a) (𝟙 M) (by simp) (Category.comp_id _).symm
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _)) h
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _))

section Change

variable (p' : B ⟶ N) (u : A ⟶ B) (w : M ⟶ N) (h : p ≫ w = u ≫ p')

/-- Map of strict fibers. -/
def change (h : p ≫ w = u ≫ p') : fiber p μ ⟶ fiber p' (w.app _ μ) :=
  pullback.map _ _ _ _ u (𝟙 _) w h (by simp [pt])

@[reassoc] theorem change_incl :
    change p μ p' u w h ≫ incl p' (w.app _ μ) = incl p μ ≫ u :=
  pullback.lift_fst _ _ _

/-- Map of the path pullbacks for the two inclusions. -/
def transport (h : p ≫ w = u ≫ p') : obj p μ a ⟶ obj p' (w.app _ μ) (u.app _ a) :=
  ContractibleLegPaths.map _ (𝟙 M) _ μ _ (𝟙 N) u w w h (by simp)

@[reassoc] theorem transport_path :
    transport p μ a p' u w h ≫ path p' (w.app _ μ) (u.app _ a) =
      path p μ a ≫ push u a :=
  map_lifted _ (𝟙 M) _ μ _ (𝟙 N) u w w h (by simp)

theorem transport_eval :
    transport p μ a p' u w h ≫ eval p' (w.app _ μ) (u.app _ a) =
      eval p μ a ≫ change p μ p' u w h :=
  by
    apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    change _ ≫ incl p' _ = _ ≫ incl p' _
    rw [Category.assoc, eval_incl, Category.assoc, change_incl, eval_incl_assoc]
    rw [← Category.assoc, transport_path, Category.assoc, push_target]

theorem transport_project {K : SSet.{v}} (d : K ⟶ obj p μ a) :
    (cylinderMappingFiberHomEquiv _ _ ((d ≫ transport p μ a p' u w h) ≫
      project p' (w.app _ μ) (u.app _ a))).val =
    (cylinderMappingFiberHomEquiv _ _ (d ≫ project p μ a)).val ≫ w :=
  map_toPath _ (𝟙 M) _ μ _ (𝟙 N) u w w h (by simp) d

variable [A.KanComplex] [B.KanComplex] [M.KanComplex] [N.KanComplex]
  [Fibration p] [Fibration p']

theorem inverse_change (hu : HasSimplicialHomotopyInverse u)
    (hw : HasSimplicialHomotopyInverse w) :
    HasSimplicialHomotopyInverse (change p μ p' u w h) :=
  hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (p := p) (p' := p') (t := pt μ) (t' := pt (w.app _ μ))
    (𝟙 _) u w (by simp [pt]) h.symm
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _)) hu hw

/-- For the homotopy fibers only the comparison of the bases has to be invertible. -/
theorem inverse_transport (hw : HasSimplicialHomotopyInverse w) :
    HasSimplicialHomotopyInverse (transport p μ a p' u w h) := by
  let := pullback_fibration_of_fixedSourceTarget a
  let := pullback_fibration_of_fixedSourceTarget (u.app _ a)
  let : (fixedSourceArrows a).KanComplex := isFibrant_of_fibration (fixedSourceArrowsTarget a)
  let : (fixedSourceArrows (u.app _ a)).KanComplex :=
    isFibrant_of_fibration (fixedSourceArrowsTarget (u.app _ a))
  have hp : HasSimplicialHomotopyInverse (push u a) :=
    homotopyInverse_of_terminal_comparison _
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (rlp_monomorphisms_fixedSourceArrows_terminal _))
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (rlp_monomorphisms_fixedSourceArrows_terminal _))
  have e : (fixedSourceArrowsTarget a ≫ p) ≫ w =
      push u a ≫ fixedSourceArrowsTarget (u.app _ a) ≫ p' := by
    rw [Category.assoc, h, push_target_assoc]
  have eq : transport p μ a p' u w h = change _ μ _ _ _ e := by
    apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    exact (transport_path p μ a p' u w h).trans (change_incl _ μ _ _ _ e).symm
  rw [eq]
  exact inverse_change _ μ _ _ _ e hp hw

end Change

end

end LeanFormalizations.Quasicategories.PathsToFiber
