module

public import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity

/-!
# Factorization through the equivalence core

A simplicial map lands in the equivalence core exactly when all its image
edges lie in the core. For a quasicategory target this says that all those
edges represent isomorphisms in the ordinary homotopy category. This is the
diagram criterion used in Cisinski's description of the vertices of
`h(B, X)` in §3.5.7.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The range of a simplicial map is contained in the actual equivalence core precisely
when the image of every edge belongs to that core. -/
theorem range_le_equivalenceCore_iff_edge_mem {B X : SSet.{u}} (f : B ⟶ X) :
    Subcomplex.range f ≤ equivalenceCore X ↔
      ∀ e : B _⦋1⦌, f.app (op ⦋1⦌) e ∈ (equivalenceCore X).obj (op ⦋1⦌) := by
  constructor
  · intro h e
    exact h _ ⟨e, rfl⟩
  · intro h
    rintro d _ ⟨s, rfl⟩ θ
    rw [← NatTrans.naturality_apply f θ.op s]
    exact edge_mem_equivalenceCore_iff.mp (h (B.map θ.op s))

/-- For a quasicategory target, the range is contained in the equivalence core
precisely when all image edges represent isomorphisms in the ordinary homotopy category. -/
theorem range_le_equivalenceCore_iff_isIso_homMk {B X : SSet.{u}} [X.Quasicategory] (f : B ⟶ X) :
    Subcomplex.range f ≤ equivalenceCore X ↔
      ∀ {v w : B _⦋0⦌} (e : B.Edge v w), IsIso (HomotopyCategory.homMk (e.map f)) := by
  rw [range_le_equivalenceCore_iff_edge_mem]
  constructor
  · intro h v w e
    exact (edge_mem_equivalenceCore_iff_isIso_homMk (e.map f)).mp (h e.edge)
  · intro h e
    exact (edge_mem_equivalenceCore_iff_isIso_homMk ((Edge.mk' e).map f)).mpr (h _)

/-- A diagram in a quasicategory factors uniquely through the actual core inclusion
precisely when it takes all edges to isomorphisms in the ordinary homotopy category. -/
theorem existsUnique_equivalenceCoreLift_iff_isIso_homMk {B X : SSet.{u}} [X.Quasicategory]
    (f : B ⟶ X) :
    (∃! g : B ⟶ (equivalenceCore X : SSet.{u}), g ≫ (equivalenceCore X).ι = f) ↔
      ∀ {v w : B _⦋0⦌} (e : B.Edge v w), IsIso (HomotopyCategory.homMk (e.map f)) := by
  rw [← range_le_equivalenceCore_iff_isIso_homMk]
  constructor
  · rintro ⟨g, rfl, _⟩ d _ ⟨s, rfl⟩
    exact (g.app d s).property
  · intro h
    refine ⟨Subcomplex.lift f h, Subcomplex.lift_ι _ _, fun g hg ↦ ?_⟩
    exact (cancel_mono (equivalenceCore X).ι).mp (hg.trans (Subcomplex.lift_ι _ _).symm)

end LeanFormalizations.Quasicategories
