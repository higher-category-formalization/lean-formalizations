module

public import LeanFormalizations.Quasicategories.FirstOuterHornRelativeSkeleton

/-!
# Extending vertex-constant first outer horns

A map of a first outer two-horn times a simplicial set, constant in
the horn coordinate at each vertex, extends to the actual triangle
with the same values at all vertices. Its relative lift starts from the
zero skeleton, where every simplex is a degeneracy of a vertex. See
HTT Proposition 4.2.1.2 and Riehl–Verity Proposition D.4.6 and
Corollary D.4.16.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

noncomputable section

private theorem exists_vertex_of_skeleton_one {P : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (x : (P.skeleton 1 : SSet.{u}).obj d) :
    ∃ a : P _⦋0⦌, P.map (d.unop.const ⦋0⦌ 0).op a = x.val := by
  rcases x with ⟨x, hx⟩
  change x ∈ (P.skeleton 1).obj d at hx
  rw [P.skeleton_succ 0, P.skeleton_zero, bot_sup_eq] at hx
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  obtain ⟨a, ha⟩ := hx
  obtain ⟨φ, eq⟩ := (Subcomplex.mem_ofSimplex_obj_iff a.val x).1 ha
  obtain rfl : φ = d.unop.const ⦋0⦌ 0 := Subsingleton.elim _ _
  exact ⟨a.val, eq⟩

private theorem vertex_const_range_le_skeleton_one {P : SSet.{u}} (a : P _⦋0⦌) :
    Subcomplex.range (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P) ≤ P.skeleton 1 := by
  intro d x hx
  obtain ⟨term, rfl⟩ := hx
  exact P.ofSimplex_le_skeleton a (by decide) d
    ((Subcomplex.mem_ofSimplex_obj_iff a _).2 ⟨d.unop.const ⦋0⦌ 0, rfl⟩)

/-- A first outer horn that is constant on each base vertex extends with that
same constant value on the whole vertex cylinder. -/
theorem exists_firstOuterTwoHorn_extension_of_vertex_constant {P X : SSet.{u}} [X.Quasicategory]
    (f : ((horn 2 0 : SSet.{u}) ⊗ P) ⟶ X) (v : P ⟶ X)
    (hV : ∀ a : P _⦋0⦌,
      ((horn 2 0 : SSet.{u}) ◁ (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P)) ≫ f =
        CartesianMonoidalCategory.snd (horn 2 0 : SSet.{u}) Δ[0] ≫ SSet.const a ≫ v) :
    ∃ g : ((Δ[2] : SSet.{u}) ⊗ P) ⟶ X,
      ((horn 2 0).ι ▷ P) ≫ g = f ∧
        ∀ a : P _⦋0⦌, ((Δ[2] : SSet.{u}) ◁ (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P)) ≫ g =
          CartesianMonoidalCategory.snd (Δ[2] : SSet.{u}) Δ[0] ≫ SSet.const a ≫ v := by
  let H := horn.{u} 2 0
  let D := (Δ[2] : SSet.{u})
  let K := (P.skeleton 1 : SSet.{u})
  let i : K ⟶ P := (P.skeleton 1).ι
  let old := CartesianMonoidalCategory.snd D K ≫ i ≫ v
  have h0 : Function.Surjective (i.app (op ⦋0⦌)) := fun x ↦
    ⟨⟨x, P.mem_skeleton x (by decide)⟩, rfl⟩
  have oldAgrees : (H.ι ▷ K) ≫ old = ((H : SSet.{u}) ◁ i) ≫ f := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨h, x⟩
    obtain ⟨a, ha⟩ := exists_vertex_of_skeleton_one x
    let o : (Δ[0] : SSet.{u}).obj d := stdSimplex.objEquiv.symm (d.unop.const ⦋0⦌ 0)
    let input : ((H : SSet.{u}) ⊗ Δ[0]).obj d := (h, o)
    have eq := ConcreteCategory.congr_hom (congr_app (hV a) d) input
    change f.app _ (h, P.map (d.unop.const ⦋0⦌ 0).op a) =
      v.app _ (P.map (d.unop.const ⦋0⦌ 0).op a) at eq
    change v.app _ x.val = f.app _ (h, x.val)
    rw [← ha]
    exact eq.symm
  have corn (n : ℕ) (c : SSet.relativeCellComplexOfMono.Cell i (n + 1)) :
      Nonempty (Edge.mk' ((((H : SSet.{u}) ◁ c.map) ≫ f).app (op ⦋1⦌)
        (firstOuterTwoHornPrismHornCorner.{u} n))).InvStruct := by
    let a := c.map.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let κ := firstOuterTwoHornPrismHornCorner.{u} n
    let o : (Δ[0] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
    let input : ((H : SSet.{u}) ⊗ Δ[0]) _⦋1⦌ := (κ.1, o)
    have eq := ConcreteCategory.congr_hom (congr_app (hV a) (op ⦋1⦌)) input
    change f.app _ (κ.1, P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) =
      v.app _ (P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) at eq
    have hk : c.map.app (op ⦋1⦌) κ.2 = P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a := by
      rw [← NatTrans.naturality_apply]
      exact congrArg (fun y ↦ c.map.app (op ⦋1⦌) y) (firstOuterTwoHornPrismHornCorner_snd n)
    have hv : v.app _ (P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) =
      (Edge.id (v.app (op ⦋0⦌) a)).edge := by
      rw [NatTrans.naturality_apply, Edge.id_edge]
      have he : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
        Subsingleton.elim _ _
      rw [he]
      rfl
    have hedge : (Edge.id (v.app (op ⦋0⦌) a)).edge =
        (((H : SSet.{u}) ◁ c.map) ≫ f).app _ κ := by
      change _ = f.app _ (κ.1, c.map.app _ κ.2)
      rw [hk, eq, hv]
    exact ⟨(Edge.InvStruct.invStructId (v.app (op ⦋0⦌) a)).ofEq hedge⟩
  obtain ⟨g, hi, hg⟩ :=
    exists_firstOuterTwoHorn_extension_of_mono_surjective_vertices i h0 f old oldAgrees corn
  refine ⟨g, hg, fun a ↦ ?_⟩
  let constK := Subcomplex.lift (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P) (vertex_const_range_le_skeleton_one a)
  have ha : constK ≫ i = (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P) := Subcomplex.lift_ι _ _
  change (D ◁ (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P)) ≫ g =
    CartesianMonoidalCategory.snd D Δ[0] ≫ SSet.const a ≫ v
  rw [← ha, whiskerLeft_comp_assoc, hi]
  dsimp only [old]
  rw [← Category.assoc (D ◁ constK), CartesianMonoidalCategory.whiskerLeft_snd]
  simp only [Category.assoc]

end

end LeanFormalizations.Quasicategories
