module

public import LeanFormalizations.Quasicategories.EquivalenceCore
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory

import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Inner horn lifting in the equivalence core

For a quasicategory, the equivalence core is itself a quasicategory and
each of its edges has inverse triangles within the core. In dimension two,
the three edges of a triangle obey two-out-of-three for invertibility.
In higher dimensions, every edge is visible in a coface of the horn.

See Brendan Murphy's
[Apache-2.0 atoms-formal development](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/Isofibration.lean)
and its [KanComplex module](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/KanComplex.lean)
and [TwoTruncated module](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/TwoTruncated.lean)
at commit `e37fd87c8cbf74b8447e5bdc11080afe75447019` for the core horn and
inverse-triangle arguments. The proof here uses explicit inverse data and
the homotopy category of the Mathlib two-truncation.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace SSet

open Truncated.HomotopyCategory₂ in
/-- An edge has both inverse triangles exactly when its class in the edge-homotopy
quotient is an isomorphism. -/
theorem edge_invStruct_iff_isIso₂ {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (e : Edge x y) :
    Nonempty e.InvStruct ↔ IsIso (homMk e.toTruncated) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨⟨homMk h.inv.toTruncated,
      h.homInvId.toTruncated.homotopyCategory₂_fac.trans (homMk_id _),
      h.invHomId.toTruncated.homotopyCategory₂_fac.trans (homMk_id _)⟩⟩
  · intro h
    obtain ⟨invEdge, hEdge⟩ := homMk_surjective (inv (homMk e.toTruncated))
    let g := Edge.ofTruncated invEdge
    have left : homMk e.toTruncated ≫ homMk g.toTruncated =
        homMk (Edge.id x).toTruncated := by
      change homMk e.toTruncated ≫ homMk invEdge = 𝟙 _
      rw [hEdge, IsIso.hom_inv_id]
    have right : homMk g.toTruncated ≫ homMk e.toTruncated =
        homMk (Edge.id y).toTruncated := by
      change homMk invEdge ≫ homMk e.toTruncated = 𝟙 _
      rw [hEdge, IsIso.inv_hom_id]
    exact ⟨⟨g, .ofTruncated (.ofHomotopyCategory₂Fac left),
      .ofTruncated (.ofHomotopyCategory₂Fac right)⟩⟩

open Truncated.HomotopyCategory₂ in
private theorem Edge.CompStruct.invStruct_twoOutOfThree {X : SSet.{u}} [X.Quasicategory]
    {x y z : X _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (s : Edge.CompStruct e f g) :
    (Nonempty e.InvStruct → Nonempty f.InvStruct → Nonempty g.InvStruct) ∧
    (Nonempty e.InvStruct → Nonempty g.InvStruct → Nonempty f.InvStruct) ∧
    (Nonempty f.InvStruct → Nonempty g.InvStruct → Nonempty e.InvStruct) := by
  simp only [edge_invStruct_iff_isIso₂, ← s.toTruncated.homotopyCategory₂_fac]
  exact ⟨fun _ _ ↦ inferInstance,
    fun _ _ ↦ IsIso.of_isIso_comp_left (homMk e.toTruncated) (homMk f.toTruncated),
    fun _ _ ↦ IsIso.of_isIso_comp_right (homMk e.toTruncated) (homMk f.toTruncated)⟩

/-- An edge belongs to the core exactly when it admits the two inverse triangles. -/
theorem edge_mem_equivalenceCore_iff {X : SSet.{u}} {s : X _⦋1⦌} :
    s ∈ (equivalenceCore X).obj (op ⦋1⦌) ↔ Nonempty (Edge.mk' s).InvStruct := by
  have hId : X.map (𝟙 ⦋1⦌).op s = s := by simp
  constructor
  · intro h
    exact hId ▸ h (𝟙 ⦋1⦌)
  · intro h θ
    by_cases hθ : Mono θ
    · obtain rfl := SimplexCategory.eq_id_of_mono θ
      exact hId.symm ▸ h
    · rw [SimplexCategory.mono_iff_injective] at hθ
      obtain ⟨j, φ, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hθ
      have hj : j = 0 := Fin.ext (by omega)
      subst j
      have heq : X.map (SimplexCategory.σ 0 ≫ φ).op s =
          X.map (SimplexCategory.σ 0).op (X.map φ.op s) := by
        rw [op_comp, Functor.map_comp_apply]
      exact ⟨(Edge.InvStruct.invStructId (X.map φ.op s)).ofEq heq.symm⟩

private theorem twoSimplex_mem_equivalenceCore {X : SSet.{u}} [X.Quasicategory]
    (s : X _⦋2⦌) (k : Fin 3)
    (h : ∀ j, j ≠ k → X.δ j s ∈ (equivalenceCore X).obj (op ⦋1⦌)) :
    s ∈ (equivalenceCore X).obj (op ⦋2⦌) := by
  obtain ⟨x, y, z, e, f, g, c, rfl⟩ := Edge.CompStruct.exists_of_simplex s
  have hi (j : Fin 3) (hj : j ≠ k) {a b : X _⦋0⦌} (edge : Edge a b)
      (he : X.δ j c.simplex = edge.edge) : Nonempty edge.InvStruct := by
    obtain ⟨I⟩ := edge_mem_equivalenceCore_iff.mp (h j hj)
    exact ⟨I.ofEq he⟩
  have all : Nonempty e.InvStruct ∧ Nonempty f.InvStruct ∧ Nonempty g.InvStruct := by
    obtain ⟨comp, cancelLeft, cancelRight⟩ := c.invStruct_twoOutOfThree
    fin_cases k
    · have he := hi 2 (by decide) e c.d₂
      have hg := hi 1 (by decide) g c.d₁
      exact ⟨he, cancelLeft he hg, hg⟩
    · have he := hi 2 (by decide) e c.d₂
      have hf := hi 0 (by decide) f c.d₀
      exact ⟨he, hf, comp he hf⟩
    · have hf := hi 0 (by decide) f c.d₀
      have hg := hi 1 (by decide) g c.d₁
      exact ⟨cancelRight hf hg, hf, hg⟩
  have face (j : Fin 3) : X.δ j c.simplex ∈ (equivalenceCore X).obj (op ⦋1⦌) := by
    refine edge_mem_equivalenceCore_iff.mpr ?_
    fin_cases j
    · exact ⟨all.2.1.some.ofEq c.d₀.symm⟩
    · exact ⟨all.2.2.some.ofEq c.d₁.symm⟩
    · exact ⟨all.1.some.ofEq c.d₂.symm⟩
  intro θ
  have hn : ¬ Function.Surjective θ.toOrderHom := by
    intro hsurj
    have := Fintype.card_le_of_surjective _ hsurj
    simp at this
  obtain ⟨j, α, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ hn
  have hα := face j α
  rwa [op_comp, Functor.map_comp_apply]

/-- In dimension at least two, a simplex lies in the core if its restriction to
a horn already lies in the core. The horn can have any index. -/
theorem mem_equivalenceCore_of_horn {X : SSet.{u}} [X.Quasicategory]
    {n : ℕ} {k : Fin (n + 3)} (s : Δ[n + 2] ⟶ X)
    (a : (Λ[n + 2, k] : SSet.{u}) ⟶ (equivalenceCore X : SSet.{u}))
    (h : Λ[n + 2, k].ι ≫ s = a ≫ (equivalenceCore X).ι) :
    yonedaEquiv s ∈ (equivalenceCore X).obj (op ⦋n + 2⦌) := by
  have face (j : Fin (n + 3)) (hj : j ≠ k) :
      X.δ j (yonedaEquiv s) ∈ (equivalenceCore X).obj (op ⦋n + 1⦌) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc k j hj, h,
      ← Category.assoc, yonedaEquiv_comp]
    exact (yonedaEquiv (horn.ι k j hj ≫ a)).2
  cases n with
  | zero => exact twoSimplex_mem_equivalenceCore _ k face
  | succ n =>
    intro θ
    let marked : Finset (Fin (n + 4)) := { k, θ.toOrderHom 0, θ.toOrderHom 1 }
    have hcard : marked.card ≤ 3 := Finset.card_le_three
    have hmarked : marked ≠ Finset.univ := by
      intro h
      rw [h, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hex : ∃ j, j ∉ marked := by
      by_contra! h
      exact hmarked (Finset.eq_univ_of_forall h)
    obtain ⟨j, hj⟩ := hex
    have hjk : j ≠ k := by
      intro h
      subst j
      exact hj (by simp [marked])
    have hmiss : ∀ x, θ.toOrderHom x ≠ j := by
      intro x h
      fin_cases x
      · exact hj (by simp [marked, ← h])
      · exact hj (by simp [marked, ← h])
    obtain ⟨α, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' θ j hmiss
    rw [op_comp, Functor.map_comp_apply]
    exact face j hjk α

/-- Inner horn lifting restricts to the equivalence core of a quasicategory. -/
theorem innerFibration_equivalenceCore_ι (A₀ : SSet.{u}) [A₀.Quasicategory] :
    InnerFibration (equivalenceCore A₀).ι := by
  refine ⟨?_⟩
  change innerHornInclusions.rlp ((equivalenceCore A₀).ι)
  intro U V j hj
  obtain @⟨n, k, _, _⟩ := hj
  refine ⟨?_⟩
  intro a b sq
  have h : Subcomplex.range b ≤ equivalenceCore A₀ := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact mem_equivalenceCore_of_horn b a sq.w.symm
  refine ⟨⟨⟨Subcomplex.lift b h, ?_, Subcomplex.lift_ι _ _⟩⟩⟩
  rw [← cancel_mono (equivalenceCore A₀).ι, Category.assoc, Subcomplex.lift_ι, sq.w]

/-- The equivalence core of a quasicategory is itself a quasicategory. -/
theorem quasicategory_equivalenceCore (A : SSet.{u}) [A.Quasicategory] :
    (equivalenceCore A : SSet.{u}).Quasicategory := by
  have := innerFibration_equivalenceCore_ι A
  exact quasicategory_of_innerFibration (equivalenceCore A).ι

/-- An edge in the core has an inverse and both inverse triangles in the core. -/
theorem edge_invStruct_equivalenceCore {A : SSet.{u}} [A.Quasicategory]
    {x y : (equivalenceCore A : SSet.{u}) _⦋0⦌}
    (e : (equivalenceCore A : SSet.{u}).Edge x y) : Nonempty e.InvStruct := by
  let C := equivalenceCore A
  have he : (e.map C.ι).edge ∈ C.obj (op ⦋1⦌) := e.edge.2
  obtain ⟨I⟩ := edge_mem_equivalenceCore_iff.mp he
  let J : (e.map C.ι).InvStruct := I.ofEq rfl
  let invEdge : A.Edge y.1 x.1 := J.inv
  have hInv : invEdge.edge ∈ C.obj (op ⦋1⦌) :=
    edge_mem_equivalenceCore_iff.mpr ⟨J.invStructInv.ofEq rfl⟩
  let inv : (C : SSet.{u}).Edge y x :=
    Edge.mk ⟨invEdge.edge, hInv⟩ (Subtype.ext invEdge.src_eq) (Subtype.ext invEdge.tgt_eq)
  have memTriangle (s : A _⦋2⦌) (h₂ : A.δ 2 s ∈ C.obj _) (h₀ : A.δ 0 s ∈ C.obj _) :
      s ∈ C.obj (op ⦋2⦌) := by
    apply twoSimplex_mem_equivalenceCore s 1
    intro j hj
    fin_cases j
    · exact h₀
    · exact (hj rfl).elim
    · exact h₂
  have hLeft : J.homInvId.simplex ∈ C.obj (op ⦋2⦌) := by
    apply memTriangle
    · exact J.homInvId.d₂.symm ▸ he
    · exact J.homInvId.d₀.symm ▸ hInv
  have hRight : J.invHomId.simplex ∈ C.obj (op ⦋2⦌) := by
    apply memTriangle
    · exact J.invHomId.d₂.symm ▸ hInv
    · exact J.invHomId.d₀.symm ▸ he
  exact ⟨⟨inv,
    Edge.CompStruct.mk ⟨J.homInvId.simplex, hLeft⟩ (Subtype.ext J.homInvId.d₂)
      (Subtype.ext J.homInvId.d₀) (Subtype.ext J.homInvId.d₁),
    Edge.CompStruct.mk ⟨J.invHomId.simplex, hRight⟩ (Subtype.ext J.invHomId.d₂)
      (Subtype.ext J.invHomId.d₀) (Subtype.ext J.invHomId.d₁)⟩⟩

-- The arrow between the two distinct vertices has inverse triangles in the core itself.
example :
    ∃ (h : coherentIso.hom.{0}.edge ∈ (equivalenceCore coherentIso.{0}).obj (op ⦋1⦌)),
      Nonempty (Edge.mk' (X := (equivalenceCore coherentIso.{0} : SSet.{0}))
        ⟨coherentIso.hom.{0}.edge, h⟩).InvStruct :=
  ⟨edge_mem_equivalenceCore_iff.mpr ⟨coherentIso.invStructHom.ofEq rfl⟩,
    edge_invStruct_equivalenceCore _⟩

end SSet
