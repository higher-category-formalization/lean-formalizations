module

public import LeanFormalizations.Quasicategories.CylinderMappingComponents
public import LeanFormalizations.Quasicategories.FinalObjectCriteria
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# A final vertex in the homotopy category

Cisinski, *Higher Categories and Homotopical Algebra*, Corollary 4.3.12.
A right-anodyne point makes each cylinder mapping fiber into it weakly
contractible. Its unique component gives the unique arrow to the same
vertex in the homotopy category.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem nonempty_unique_components_of_terminal_rlp {K : SSet.{u}}
    (h : (monomorphisms SSet.{u}).rlp (terminal.from K)) :
    Nonempty (Unique (π₀ K)) := by
  have fill (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ K) :
      ∃ g : (Δ[n] : SSet.{u}) ⟶ K, ∂Δ[n].ι ≫ g = f := by
    let sq : CommSq f ∂Δ[n].ι (terminal.from K) (terminal.from (Δ[n] : SSet.{u})) :=
      ⟨terminal.hom_ext _ _⟩
    obtain ⟨lift⟩ := ((h _ inferInstance).sq_hasLift sq).exists_lift
    exact ⟨lift.l, lift.fac_left⟩
  have initialBoundary : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  obtain ⟨v, -⟩ := fill 0 (initialBoundary.to K)
  let y := SSet.yonedaEquiv v
  have hy : IsFinal K y := fun n f _ ↦ fill (n + 1) f
  refine ⟨{ default := π₀.mk y, uniq := ?_ }⟩
  intro c
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  obtain ⟨e, hs, ht⟩ := hy.exists_hom x
  exact π₀.sound (Edge.mk e hs ht)

/-- If the point inclusion at `y` is right anodyne, the object it represents
is terminal in the homotopy category. -/
noncomputable def isTerminal_homotopyCategory_mk_of_rightAnodyne {X : SSet.{u}}
    [X.Quasicategory] (y : X _⦋0⦌)
    (hy : rightAnodyneExtensions (SSet.const y : Δ[0] ⟶ X)) :
    IsTerminal (SSet.HomotopyCategory.mk y) := by
  have contractible := ((finalObjectCriteria_tfae y).out 1 2).1 hy
  letI (a : X.HomotopyCategory) : Unique (a ⟶ SSet.HomotopyCategory.mk y) := by
    induction a using SSet.HomotopyCategory.rec with
    | mk x =>
      letI := cylinderMappingFiber_kanComplex x y
      have hlift := (isWeaklyContractible_iff_rlp_monomorphisms
        (cylinderMappingFiber x y)).1 (contractible x)
      exact (cylinderMappingFiberComponentsEquiv x y).uniqueCongr
        (Classical.choice (nonempty_unique_components_of_terminal_rlp hlift))
  exact IsTerminal.ofUnique _

/-- A vertex satisfying the final-object boundary criterion represents a
terminal object of the homotopy category. -/
noncomputable def IsFinal.isTerminal_homotopyCategory_mk {X : SSet.{u}}
    [X.Quasicategory] {y : X _⦋0⦌} (hy : IsFinal X y) :
    IsTerminal (SSet.HomotopyCategory.mk y) :=
  isTerminal_homotopyCategory_mk_of_rightAnodyne y (IsFinal.rightAnodyneExtensions_point hy)

end LeanFormalizations.Quasicategories
