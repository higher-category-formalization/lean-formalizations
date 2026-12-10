module

public import LeanFormalizations.Quasicategories.FinalObjects
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The space of final vertices

For a quasicategory, Lurie's *Higher Topos Theory*, Proposition 1.2.12.9, identifies the
full simplicial subset on the final vertices as either empty or a contractible Kan complex.
The argument uses the boundary-lifting definition of finality (Definition 1.2.12.3), so
it applies to any simplicial set equipped with final vertices in that sense.

The restriction-map proof in `finalVertices` adapts `fullSubcomplexOnVertices` by
unaoya in SerrePositivity at commit `d5ba1dd6c7b8fe902324105c69cf61dc4124e6ac`.
The Apache-2.0 license for that fragment is included in
`LICENSES/SerrePositivity-Apache-2.0.txt`. [Upstream source](https://github.com/unaoya/SerrePositivity/blob/d5ba1dd6c7b8fe902324105c69cf61dc4124e6ac/SerrePositivity/InfinityCategories/Kerodon/TheHomotopyTheoryOfInfinityCategories/TruncatedObjectsAndHigherHomotopyCategories/TerminalVertices.lean#L24-L33)
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The full simplicial subcomplex consisting of the simplices whose vertices are all final. -/
def finalVertices (X : SSet.{u}) : X.Subcomplex where
  obj d := { x | ∀ v : ⦋0⦌ ⟶ d.unop, IsFinal X (X.map v.op x) }
  map {d e} f := by
    intro x hx v
    simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using hx (v ≫ f.unop)

/-- A vertex belongs to the final-vertex subcomplex exactly when it is final in the ambient
simplicial set. -/
@[simp]
theorem mem_finalVertices_obj_zero {X : SSet.{u}} (x : X _⦋0⦌) :
    x ∈ (finalVertices X).obj (op ⦋0⦌) ↔ IsFinal X x := by
  constructor
  · intro hx
    simpa only [op_id, Functor.map_id_apply] using hx (𝟙 ⦋0⦌)
  · intro hx v
    change ⦋0⦌ ⟶ ⦋0⦌ at v
    have hv : v = 𝟙 ⦋0⦌ := by
      apply SimplexCategory.Hom.ext_zero_left
      apply Fin.ext
      exact Nat.lt_one_iff.mp (v.toOrderHom 0).isLt
    simpa only [hv, op_id, Functor.map_id_apply] using hx

/-- The space of final vertices is empty exactly when there are no final vertices. -/
theorem finalVertices_eq_bot_iff (X : SSet.{u}) :
    finalVertices X = ⊥ ↔ ¬ ∃ x : X _⦋0⦌, IsFinal X x := by
  constructor
  · rintro h ⟨x, hx⟩
    have hmem := (mem_finalVertices_obj_zero x).2 hx
    rw [h] at hmem
    exact hmem
  · intro h
    apply le_antisymm ?_ bot_le
    intro d x hx
    let v : ⦋0⦌ ⟶ d.unop := SimplexCategory.const _ _ 0
    exact (h ⟨X.map v.op x, hx v⟩).elim

/-- If there is a final vertex, the full subcomplex on all final vertices has fillers for
every boundary, including the empty boundary in dimension zero. -/
theorem finalVertices_boundaryFilling {X : SSet.{u}}
    (h : ∃ x : X _⦋0⦌, IsFinal X x) (n : ℕ)
    (f : (∂Δ[n] : SSet.{u}) ⟶ (finalVertices X : SSet.{u})) :
    ∃ g : Δ[n] ⟶ (finalVertices X : SSet.{u}), ∂Δ[n].ι ≫ g = f := by
  cases n with
  | zero =>
    obtain ⟨x, hx⟩ := h
    refine ⟨SSet.yonedaEquiv.symm ⟨x, (mem_finalVertices_obj_zero x).2 hx⟩, ?_⟩
    exact SSet.boundary.hom_ext₀
  | succ n =>
    let A := finalVertices X
    let x := f.app (op ⦋0⦌) (boundaryLastVertex n)
    have hx : IsFinal X x.val := (mem_finalVertices_obj_zero x.val).1 x.property
    obtain ⟨g, hg⟩ := hx n (f ≫ A.ι) rfl
    have hA : SSet.Subcomplex.range g ≤ A := by
      rintro d _ ⟨s, rfl⟩ v
      let t : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
        ⟨Δ[n + 1].map v.op s, by
          rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
          trivial⟩
      have hnat := ConcreteCategory.congr_hom (g.naturality v.op) s
      have ht := ConcreteCategory.congr_hom (congr_app hg (op ⦋0⦌)) t
      change g.app (op ⦋0⦌) (Δ[n + 1].map v.op s) =
        X.map v.op (g.app d s) at hnat
      change g.app (op ⦋0⦌) t.val = (f.app (op ⦋0⦌) t).val at ht
      rw [← hnat, show Δ[n + 1].map v.op s = t.val from rfl, ht]
      exact (mem_finalVertices_obj_zero _).1 (f.app (op ⦋0⦌) t).property
    refine ⟨SSet.Subcomplex.lift g hA, ?_⟩
    apply (cancel_mono A.ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι, hg]

open SSet.modelCategoryQuillen in
/-- A nonempty space of final vertices has the right lifting property against all
monomorphisms over the point, i.e. its terminal projection is a trivial Kan fibration. -/
theorem finalVertices_trivialFibration {X : SSet.{u}}
    (h : ∃ x : X _⦋0⦌, IsFinal X x) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (terminal.from (finalVertices X : SSet.{u})) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f _} _ ↦ ?_⟩
  obtain ⟨g, hg⟩ := finalVertices_boundaryFilling h n f
  exact ⟨⟨⟨g, hg, by subsingleton⟩⟩⟩

open SSet.modelCategoryQuillen in
/-- If final vertices exist, their full subcomplex is Kan. Its contractibility is witnessed
by the trivial-fibration statement `finalVertices_trivialFibration`. -/
theorem finalVertices_kanComplex {X : SSet.{u}}
    (h : ∃ x : X _⦋0⦌, IsFinal X x) :
    SSet.KanComplex (finalVertices X : SSet.{u}) := by
  change HomotopicalAlgebra.Fibration (terminal.from (finalVertices X : SSet.{u}))
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact MorphismProperty.antitone_rlp J_le_monomorphisms _ (finalVertices_trivialFibration h)

/-- Joyal's result, HTT Proposition 1.2.12.9. The space of final vertices is empty or a Kan complex
whose terminal projection is a trivial Kan fibration, expressing its contractibility. -/
theorem finalVertices_eq_bot_or_contractibleKan (X : SSet.{u}) :
    finalVertices X = ⊥ ∨
      (SSet.KanComplex (finalVertices X : SSet.{u}) ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp
          (terminal.from (finalVertices X : SSet.{u}))) := by
  by_cases h : ∃ x : X _⦋0⦌, IsFinal X x
  · exact Or.inr ⟨finalVertices_kanComplex h, finalVertices_trivialFibration h⟩
  · exact Or.inl ((finalVertices_eq_bot_iff X).2 h)

example :
    (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) ∈
      (finalVertices (Δ[1] : SSet.{u})).obj (op ⦋0⦌) :=
  (mem_finalVertices_obj_zero _).2 isFinal_stdSimplexOne_one

example :
    (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) ∉
      (finalVertices (Δ[1] : SSet.{u})).obj (op ⦋0⦌) :=
  fun h ↦ not_isFinal_stdSimplexOne_zero ((mem_finalVertices_obj_zero _).1 h)

example : finalVertices (∂Δ[0] : SSet.{u}) = ⊥ := by
  apply (finalVertices_eq_bot_iff _).2
  rintro ⟨⟨x, hx⟩, _⟩
  rw [SSet.boundary_zero] at hx
  exact hx

end LeanFormalizations.Quasicategories
