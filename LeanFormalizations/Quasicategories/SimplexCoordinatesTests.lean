module

import LeanFormalizations.Quasicategories.SimplexCoordinatesLanding
import LeanFormalizations.Quasicategories.FinalObjects

/-! Restriction to a proper union of two beads, and the two different defects seen
by the walking edge: omitting a vertex or omitting just its successor edge. -/
open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories SimplexCoordinate
open scoped Simplicial
namespace LeanFormalizations.Quasicategories.SimplexCoordinateTests

private abbrev e (i : Fin 2) := (stdSimplex.spineId.{0} 2).arrow i
private abbrev A : (Δ[2] : SSet.{0}).Subcomplex := ⨆ i : Fin 2, Subcomplex.ofSimplex (e i)
private theorem step (i : Fin 2) : e i ∈ A.obj (op ⦋1⦌) :=
  (Subcomplex.ofSimplex_le_iff _ _).1 (le_iSup (fun k ↦ Subcomplex.ofSimplex (e k)) i)
private theorem atEnd (i j : Fin 2) : stdSimplex.obj₀Equiv.symm (e i j) ∈ A.obj (op ⦋0⦌) := by
  have eq : vertex (e i) j = stdSimplex.obj₀Equiv.symm (e i j) := stdSimplex.obj₀Equiv.injective (Equiv.apply_symm_apply _ _).symm
  exact eq ▸ A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op (step i)
private theorem spine : ContainsSpine A := by
  refine ⟨?_, step⟩
  intro j; fin_cases j
  · exact atEnd 0 0
  · exact atEnd 1 0
  · exact atEnd 1 1

-- The first bead maps over 0–2 and the second over 2–3. There is no single
-- interval witnessing the landing condition for the whole source.
private def lo (j : Bool) : Fin 4 := if j then 2 else 0
private def hi (j : Bool) : Fin 4 := if j then 3 else 2
private abbrev B := cover.{0} lo hi
private abbrev θ := SimplexCategory.δ (1 : Fin 4)
private theorem fits : Fits A B θ := by
  apply (fits_cover_iff A e rfl lo hi θ).2
  intro i; fin_cases i
  · exact ⟨false, by decide, by decide⟩
  · exact ⟨true, by decide, by decide⟩
private abbrev f := fromOrdinal A B θ fits
example : toOrdinal A B spine f = θ := congrArg Subtype.val ((mapsEquiv A B spine).apply_symm_apply ⟨θ,fits⟩)
example : (f.app (op ⦋1⦌) ⟨e 0, step 0⟩).val 1 = 2 ∧ (f.app (op ⦋1⦌) ⟨e 1, step 1⟩).val 1 = 3 := by decide
example : ¬ ∃ j, ∀ i, lo j ≤ θ.toOrderHom (e i 0) ∧ θ.toOrderHom (e i 1) ≤ hi j := by decide

-- The actual restricted map factors into B. Its ambient extension, evaluated
-- on the full triangle, does not: looking only at restrictions cannot give that stronger claim.
example : ¬ ∃ k : (Δ[2] : SSet.{0}) ⟶ (B : SSet.{0}), k ≫ B.ι = stdSimplex.map θ := by
  rintro ⟨k,hk⟩
  let z : (Δ[2] : SSet.{0}) _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)
  obtain ⟨j,hj⟩ := (mem_cover_iff lo hi (k.app _ z).val).1 (k.app _ z).property
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app hk (op ⦋2⦌)) z
  change (k.app _ z).val = (stdSimplex.map θ).app _ z at eq
  rw [eq] at hj
  exact (by decide : ¬ ∃ j, lo j ≤ θ.toOrderHom 0 ∧ θ.toOrderHom 2 ≤ hi j) ⟨j,hj⟩

-- With no vertex, two distinct cuts already coincide on the zero-dimensional boundary.
example : ¬ Function.Injective (restrict (boundary.{0} 0) (n := 1)) := by
  intro h
  have hv := vertices_of_injective _ h 0
  simp only [boundary_zero, Subfunctor.bot_obj, Set.notMem_empty] at hv

example : restrict (boundary.{0} 0) (SimplexCategory.δ (0 : Fin 2)) = restrict (boundary.{0} 0) (SimplexCategory.δ 1) ∧
    SimplexCategory.δ (0 : Fin 2) ≠ SimplexCategory.δ 1 := ⟨boundary.hom_ext₀, by decide⟩

-- On the boundary of the interval exchange the two endpoints. They are all
-- present, so restriction is injective, but the reversed labelling does not extend.
private abbrev endMap (i : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ i
private abbrev reversed := boundaryOneOfVertices (SSet.yonedaEquiv (endMap 0)) (SSet.yonedaEquiv (endMap 1))
example : Function.Injective (restrict (boundary.{0} 1) (n := 1)) ∧
    ¬ ∃ k : ⦋1⦌ ⟶ ⦋1⦌, restrict (boundary.{0} 1) k = reversed := by
  constructor
  · intro a b h
    apply stdSimplex.{0}.map_injective
    exact stdSimplex_hom_ext_of_surjective_vertices _ (surjective_vertices_boundary_ι (by decide : 0 < 1)) h
  · rintro ⟨k,h⟩
    have face (i : Fin 2) := congrArg (boundary.ι i ≫ ·) h
    have at0 := face 1; have at1 := face 0
    simp only [restrict, ← Category.assoc, boundary.ι_ι, reversed, boundaryOneOfVertices_face] at at0 at1
    have eq0 : SimplexCategory.δ (1 : Fin 2) ≫ k = SimplexCategory.δ (0 : Fin 2) :=
      stdSimplex.{0}.map_injective (by rw [Functor.map_comp]; exact at0)
    have eq1 : SimplexCategory.δ (0 : Fin 2) ≫ k = SimplexCategory.δ (1 : Fin 2) :=
      stdSimplex.{0}.map_injective (by rw [Functor.map_comp]; exact at1)
    have b : k.toOrderHom 0 = 1 := congrArg (fun l : ⦋0⦌ ⟶ ⦋1⦌ ↦ l.toOrderHom 0) eq0
    have a : k.toOrderHom 1 = 0 := congrArg (fun l : ⦋0⦌ ⟶ ⦋1⦌ ↦ l.toOrderHom 0) eq1
    have hm := k.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    rw [a,b] at hm; exact (by decide : ¬ (1 : Fin 2) ≤ 0) hm

end LeanFormalizations.Quasicategories.SimplexCoordinateTests
