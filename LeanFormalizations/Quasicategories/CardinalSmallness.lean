module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Cardinal bounds for simplicial diagrams

The size condition used for the diagram shapes in *Higher Topos Theory*,
Definition 5.3.1.7, counts nondegenerate simplices in all degrees. The finite case
is the diagram size used in the proof of Lemma 5.3.1.14.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

/-- A simplicial set is `κ`-small when it has strictly fewer than `κ` nondegenerate simplices. -/
def IsKappaSmall (X : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  HasCardinalLT X.N κ

/-- The diagram shapes of size strictly below `ℵ₀` are exactly the finite simplicial sets. -/
theorem isKappaSmall_aleph0_iff (X : SSet.{u}) :
    IsKappaSmall X Cardinal.aleph0.{v} ↔ X.Finite := by
  rw [IsKappaSmall, hasCardinalLT_aleph0_iff]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.finite⟩

/-- A monomorphism into a `κ`-small simplicial set has a `κ`-small domain. -/
theorem IsKappaSmall.of_mono {X Y : SSet.{u}} {κ : Cardinal.{v}}
    (hY : IsKappaSmall Y κ) (f : X ⟶ Y) [Mono f] : IsKappaSmall X κ := by
  let mapN (x : X.N) : Y.N :=
    SSet.N.mk (f.app _ x.simplex)
      ((SSet.nonDegenerate_iff_of_mono f x.simplex).2 x.nonDegenerate)
  refine HasCardinalLT.of_injective hY mapN ?_
  intro x y h
  obtain ⟨n, x, rfl⟩ := x.mk_surjective
  obtain ⟨m, y, rfl⟩ := y.mk_surjective
  have hn : n = m := congr_arg (fun z : Y.N ↦ z.dim) h
  subst m
  have hs : SSet.S.mk (f.app (op ⦋n⦌) x.val) = SSet.S.mk (f.app (op ⦋n⦌) y.val) :=
    congr_arg (fun z : Y.N ↦ z.toS) h
  have hmap := (SSet.S.ext_iff _ _).1 hs
  have hxy : x = y := Subtype.ext (injective_of_mono (f.app _) hmap)
  subst y
  rfl

/-- Every subcomplex of a `κ`-small simplicial set is `κ`-small. -/
theorem IsKappaSmall.subcomplex {X : SSet.{u}} {κ : Cardinal.{v}}
    (hX : IsKappaSmall X κ) (A : X.Subcomplex) : IsKappaSmall (A : SSet.{u}) κ :=
  hX.of_mono A.ι

/-- The vertices of a `κ`-small simplicial set have cardinality strictly less than `κ`. -/
theorem IsKappaSmall.vertices {X : SSet.{u}} {κ : Cardinal.{v}} (hX : IsKappaSmall X κ) :
    HasCardinalLT (X _⦋0⦌) κ := by
  refine HasCardinalLT.of_injective hX (fun x : X _⦋0⦌ ↦ SSet.N.mk (n := 0) x (by simp)) ?_
  intro x y h
  have hs : SSet.S.mk (dim := 0) x = SSet.S.mk (dim := 0) y := congrArg SSet.N.toS h
  exact (SSet.S.ext_iff x y).1 hs

/-- The image of the vertices of a `κ`-small diagram is again strictly smaller than `κ`. -/
theorem IsKappaSmall.vertexRange {X Y : SSet.{u}} {κ : Cardinal.{v}} (hX : IsKappaSmall X κ)
    (f : X ⟶ Y) : HasCardinalLT (Set.range (f.app (op ⦋0⦌))) κ := by
  refine hX.vertices.of_surjective (fun x ↦ ⟨f.app (op ⦋0⦌) x, Set.mem_range_self x⟩) ?_
  rintro ⟨y, x, rfl⟩
  exact ⟨x, rfl⟩

example : HasCardinalLT
    (Set.range ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[0]).app
      (op ⦋0⦌))) Cardinal.aleph0.{v} :=
  ((isKappaSmall_aleph0_iff _).2 inferInstance).vertexRange _

example : IsKappaSmall (Δ[1] : SSet.{u}) Cardinal.aleph0.{v} :=
  (isKappaSmall_aleph0_iff _).2 inferInstance

end LeanFormalizations.Quasicategories
