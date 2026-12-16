module

public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.SimplicialJoin
import all LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.KanHomotopyInverse

/-!
# Weak contractibility in the Kan localization

A weakly contractible Kan complex lifts against all simplicial boundaries.
For arbitrary simplicial sets, anodyne extensions preserve and reflect the
weak-contractibility condition. The anodyne apex inclusion gives weak
contractibility of the right cone on every simplicial set.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

variable {A B : SSet.{u}}

/-- Weak contractibility means that the map to the point becomes an
isomorphism after Kan replacement and passage to homotopy classes. -/
@[expose] def IsWeaklyContractible (X : SSet.{u}) : Prop :=
  IsIso (toKanHomotopyCategory.map (terminal.from X))

/-- Weak contractibility is invariant along maps inverted by Kan localization. -/
theorem isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map
    (f : A ⟶ B) (hf : IsIso (toKanHomotopyCategory.map f)) :
    IsWeaklyContractible A ↔ IsWeaklyContractible B := by
  unfold IsWeaklyContractible
  rw [show terminal.from A = f ≫ terminal.from B from terminal.hom_ext _ _,
    toKanHomotopyCategory.map_comp]
  exact ⟨fun _ ↦ IsIso.of_isIso_comp_left (toKanHomotopyCategory.map f) _, fun _ ↦ inferInstance⟩

/-- An anodyne extension preserves and reflects weak contractibility. -/
theorem isWeaklyContractible_iff_of_anodyneExtensions {f : A ⟶ B} (hf : anodyneExtensions f) :
    IsWeaklyContractible A ↔ IsWeaklyContractible B :=
  isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map f
    (isIso_toKanHomotopyCategory_map_of_anodyneExtensions hf)

/-- A Kan complex is weakly contractible exactly when its terminal map lifts
against every simplicial monomorphism. -/
theorem isWeaklyContractible_iff_rlp_monomorphisms (A : SSet.{u}) [A.KanComplex] :
    IsWeaklyContractible A ↔ (monomorphisms SSet.{u}).rlp (terminal.from A) := by
  let : KanComplex (⊤_ SSet.{u}) := kanComplex_terminal
  unfold IsWeaklyContractible
  rw [isIso_toKanHomotopyCategory_map_iff_of_kan]
  constructor
  · rintro ⟨t, ⟨H⟩, ⟨K⟩⟩
    exact rlp_monomorphisms_of_fibration_of_homotopyInverse _ t H K
  · exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _

/-- The actual right join cone on any simplicial set is weakly contractible. -/
theorem isWeaklyContractible_simplicialJoin_point (K : SSet.{u}) :
    IsWeaklyContractible (simplicialJoin K (Δ[0] : SSet.{u})) := by
  apply (isWeaklyContractible_iff_of_anodyneExtensions
    (rightAnodyneExtensions_le_anodyneExtensions _
      (rightAnodyneExtensions_simplicialJoinInr_point K))).1
  unfold IsWeaklyContractible
  let e := SSet.stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso terminalIsTerminal
  rw [show terminal.from (Δ[0] : SSet.{u}) = e.hom from terminal.hom_ext _ _]
  infer_instance

end LeanFormalizations.Quasicategories
