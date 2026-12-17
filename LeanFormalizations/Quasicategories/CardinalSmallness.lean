module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Cardinal bounds for simplicial diagrams

The size condition used for the diagram shapes in *Higher Topos Theory*,
Definition 5.3.1.7, counts nondegenerate simplices in all degrees. The finite case
is the diagram size used in the proof of Lemma 5.3.1.14.

The epi bound was requested by Dharmavati213 in
[Hub #1692](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1692).
See [Book #194](https://github.com/higher-category-formalization/higher-topos-theory/pull/194)
at `eb72d03bc84438144be77f81969abc3538d83461`.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v w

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

/-- An epi cannot increase the number of nondegenerate simplices.
Choose degreewise preimages. Degenerate simplices map to degenerate ones. -/
theorem hasCardinalLT_nonDegenerate_of_epi {X Y : SSet.{u}} (g : X ⟶ Y) [Epi g]
    {κ : Cardinal.{v}} (hX : HasCardinalLT X.N κ) : HasCardinalLT Y.N κ := by
  have lift (y : Y.N) : ∃ x : X.N, SSet.S.map g x.toS = y.toS := by
    obtain ⟨n, y, rfl⟩ := y.mk_surjective
    have : Epi (g.app (op ⦋n⦌)) := (NatTrans.epi_iff_epi_app g).mp inferInstance _
    obtain ⟨x, hx⟩ := (epi_iff_surjective _).mp this y.val
    have hx' := SSet.nonDegenerate_of_app_apply g (x := x) (hx.symm ▸ y.property)
    refine ⟨SSet.N.mk x hx', ?_⟩
    exact congrArg (fun z : Y _⦋n⦌ ↦ SSet.S.mk z) hx
  choose preimage spec using lift
  apply hX.of_injective preimage
  intro x y h
  exact (SSet.N.ext_iff _ _).mpr ((spec x).symm.trans ((congrArg (fun z : X.N ↦
    SSet.S.map g z.toS) h).trans (spec y)))

/-- Every subcomplex of a `κ`-small simplicial set is `κ`-small. -/
theorem IsKappaSmall.subcomplex {X : SSet.{u}} {κ : Cardinal.{v}}
    (hX : IsKappaSmall X κ) (A : X.Subcomplex) : IsKappaSmall (A : SSet.{u}) κ :=
  hX.of_mono A.ι

/-- A union of fewer than `κ` many `κ`-small subcomplexes is `κ`-small for regular `κ`. -/
theorem IsKappaSmall.iSup {X : SSet.{u}} {ι : Type w} {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (A : ι → X.Subcomplex) (hι : HasCardinalLT ι κ)
    (hA : ∀ i, IsKappaSmall (A i : SSet.{u}) κ) :
    IsKappaSmall (⨆ i, A i : X.Subcomplex) κ := by
  let incl (i : ι) := SSet.Subcomplex.homOfLE (le_iSup A i)
  let mapN (i : ι) (x : (A i : SSet.{u}).N) : ((⨆ i, A i : X.Subcomplex) : SSet.{u}).N :=
    SSet.N.mk ((incl i).app _ x.simplex)
      ((SSet.nonDegenerate_iff_of_mono (incl i) x.simplex).2 x.nonDegenerate)
  refine (hasCardinalLT_sigma (fun i ↦ (A i : SSet.{u}).N) κ hι hA).of_surjective
    (fun x ↦ mapN x.1 x.2) ?_
  intro y
  obtain ⟨n, ⟨⟨x, hx⟩, hy⟩, rfl⟩ := y.mk_surjective
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  have hnd : (⟨x, hi⟩ : (A i : SSet.{u}) _⦋n⦌) ∈ (A i : SSet.{u}).nonDegenerate n :=
    (SSet.nonDegenerate_iff_of_mono (incl i) ⟨x, hi⟩).1 hy
  exact ⟨⟨i, SSet.N.mk ⟨x, hi⟩ hnd⟩, rfl⟩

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
