module

public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Literal composition triangles and Joyal's coherence lemma

Cisinski 1.6.2 and 1.6.4, 30 July 2026, printed pp. 22–23.
The stock 2-truncated quasicategory fills the two inner 3-horn boundaries
on the six prescribed edges. The comparison with an actual triangular
boundary uses the original three face maps. The one-skeleton formulation
restricts the same simplicial map along each of the four cofaces.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Given an actual boundary map with its three typed edges, a composition
structure is exactly a filler of that boundary. No fibrancy hypothesis. -/
theorem literalTriangle_extension_iff {X : SSet.{u}}
    {x₀ x₁ x₂ : X _⦋0⦌} {e₀₁ : X.Edge x₀ x₁}
    {e₁₂ : X.Edge x₁ x₂} {e₀₂ : X.Edge x₀ x₂}
    (b : (∂Δ[2] : SSet.{u}) ⟶ X)
    (h₂ : yonedaEquiv (boundary.ι 2 ≫ b) = e₀₁.edge)
    (h₀ : yonedaEquiv (boundary.ι 0 ≫ b) = e₁₂.edge)
    (h₁ : yonedaEquiv (boundary.ι 1 ≫ b) = e₀₂.edge) :
    Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) ↔
      ∃ t : (Δ[2] : SSet.{u}) ⟶ X, ∂Δ[2].ι ≫ t = b := by
  constructor
  · rintro ⟨t⟩
    refine ⟨yonedaEquiv.symm t.simplex, ?_⟩
    apply boundary.hom_ext
    intro i
    rw [boundary.ι_ι_assoc]
    apply yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    fin_cases i
    · exact t.d₀.trans h₀.symm
    · exact t.d₁.trans h₁.symm
    · exact t.d₂.trans h₂.symm
  · rintro ⟨t, ht⟩
    refine ⟨Edge.CompStruct.mk (yonedaEquiv t) ?_ ?_ ?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, ht]
      exact h₂
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, ht]
      exact h₀
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, ht]
      exact h₁

/-- Cisinski 1.6.2. For the six fixed edges of a tetrahedron,
commutativity of faces 0 and 3 makes the two remaining triangle-filler
propositions equivalent. No filling of the full tetrahedron assumed. -/
theorem tetrahedral_commute_iff {Q : SSet.{u}} [Q.Quasicategory]
    {x₀ x₁ x₂ x₃ : Q _⦋0⦌}
    {e₀₁ : Q.Edge x₀ x₁} {e₁₂ : Q.Edge x₁ x₂} {e₂₃ : Q.Edge x₂ x₃}
    {e₀₂ : Q.Edge x₀ x₂} {e₁₃ : Q.Edge x₁ x₃} {e₀₃ : Q.Edge x₀ x₃}
    (t₃ : Edge.CompStruct e₀₁ e₁₂ e₀₂) (t₀ : Edge.CompStruct e₁₂ e₂₃ e₁₃) :
    Nonempty (Edge.CompStruct e₀₂ e₂₃ e₀₃) ↔
      Nonempty (Edge.CompStruct e₀₁ e₁₃ e₀₃) := by
  constructor
  · rintro ⟨t₁⟩
    obtain ⟨t₂⟩ := Truncated.Quasicategory₂.fill32
      t₃.toTruncated t₀.toTruncated t₁.toTruncated
    exact ⟨Edge.CompStruct.ofTruncated t₂⟩
  · rintro ⟨t₂⟩
    obtain ⟨t₁⟩ := Truncated.Quasicategory₂.fill31
      t₃.toTruncated t₀.toTruncated t₂.toTruncated
    exact ⟨Edge.CompStruct.ofTruncated t₁⟩

/-- The first of Cisinski's four relations is the actual triangle with
identity source leg; it is an equivalence relation. -/
theorem prescribedSourceIdentityHomotopy_equivalence (Q : SSet.{u}) [Q.Quasicategory]
    (x y : Q _⦋0⦌) :
    Equivalence (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct (Edge.id x) f g)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    exact ⟨Edge.CompStruct.idComp f⟩
  · intro f g h
    change Truncated.HomotopicR f.toTruncated g.toTruncated at h
    exact Truncated.HomotopicR.symm h
  · intro f g h hfg hgh
    change Truncated.HomotopicR f.toTruncated g.toTruncated at hfg
    change Truncated.HomotopicR g.toTruncated h.toTruncated at hgh
    exact Truncated.HomotopicR.trans hfg hgh

/-- Cisinski 1.6.4: the four actual identity-leg triangle propositions
coincide, with the orientation of the identity leg retained. -/
theorem prescribedIdentityHomotopy_relations {Q : SSet.{u}} [Q.Quasicategory]
    {x y : Q _⦋0⦌} (f g : Q.Edge x y) :
    (Nonempty (Edge.CompStruct (Edge.id x) f g) ↔
      Nonempty (Edge.CompStruct f (Edge.id y) g)) ∧
    (Nonempty (Edge.CompStruct (Edge.id x) f g) ↔
      Nonempty (Edge.CompStruct (Edge.id x) g f)) ∧
    (Nonempty (Edge.CompStruct (Edge.id x) f g) ↔
      Nonempty (Edge.CompStruct g (Edge.id y) f)) := by
  have hLR (a b : Q.Edge x y) :
      Nonempty (Edge.CompStruct (Edge.id x) a b) ↔
        Nonempty (Edge.CompStruct a (Edge.id y) b) :=
    (Truncated.homotopicL_iff_homotopicR
      (f := a.toTruncated) (g := b.toTruncated)).symm
  have hv := prescribedSourceIdentityHomotopy_equivalence Q x y
  have hs : Nonempty (Edge.CompStruct (Edge.id x) f g) ↔
      Nonempty (Edge.CompStruct (Edge.id x) g f) := ⟨hv.symm, hv.symm⟩
  exact ⟨hLR f g, hs, hs.trans (hLR g f)⟩

/-- All four original relations are equivalence relations, by their actual
pointwise logical equivalence. -/
theorem prescribedIdentityHomotopy_all_equivalence (Q : SSet.{u}) [Q.Quasicategory]
    (x y : Q _⦋0⦌) :
    Equivalence (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct (Edge.id x) f g)) ∧
    Equivalence (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct f (Edge.id y) g)) ∧
    Equivalence (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct (Edge.id x) g f)) ∧
    Equivalence (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct g (Edge.id y) f)) := by
  have h := prescribedSourceIdentityHomotopy_equivalence Q x y
  have h₂ : (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct (Edge.id x) f g)) =
      (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct f (Edge.id y) g)) :=
    funext fun f ↦ funext fun g ↦ propext (prescribedIdentityHomotopy_relations f g).1
  have h₃ : (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct (Edge.id x) f g)) =
      (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct (Edge.id x) g f)) :=
    funext fun f ↦ funext fun g ↦ propext (prescribedIdentityHomotopy_relations f g).2.1
  have h₄ : (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct (Edge.id x) f g)) =
      (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct g (Edge.id y) f)) :=
    funext fun f ↦ funext fun g ↦ propext (prescribedIdentityHomotopy_relations f g).2.2
  exact ⟨h, h₂ ▸ h, h₃ ▸ h, h₄ ▸ h⟩

end LeanFormalizations.Quasicategories

namespace LeanFormalizations.Quasicategories.TetrahedralOneSkeleton

/-- Mathlib's skeleton index is exclusive, so index `2` gives the original
one-skeleton of the standard tetrahedron. -/
abbrev oneSkeleton : (Δ[3] : SSet.{u}).Subcomplex :=
  (Δ[3] : SSet.{u}).skeleton 2

/-- The vertex with index `i` in the one-skeleton of the standard tetrahedron. -/
@[expose] def vertex (i : Fin 4) : (oneSkeleton : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, (Δ[3] : SSet.{u}).mem_skeleton _ (n := 2) (by decide)⟩

@[simp]
theorem vertex_val (i : Fin 4) :
    (vertex.{u} i).val = stdSimplex.obj₀Equiv.symm i :=
  rfl

/-- The standard edge with its prescribed endpoints, regarded as an edge of the one-skeleton. -/
@[expose] def edge (a b : Fin 4) (hab : a ≤ b) : (oneSkeleton : SSet.{u}).Edge (vertex a) (vertex b) :=
  Edge.mk ⟨stdSimplex.edge 3 a b hab, (Δ[3] : SSet.{u}).mem_skeleton _ (n := 2) (by decide)⟩
    (by
      apply Subtype.ext
      apply stdSimplex.obj₀Equiv.injective
      change (Δ[3] : SSet.{u}).δ 1 (stdSimplex.edge 3 a b hab) 0 = a
      rfl)
    (by
      apply Subtype.ext
      apply stdSimplex.obj₀Equiv.injective
      change (Δ[3] : SSet.{u}).δ 0 (stdSimplex.edge 3 a b hab) 0 = b
      rfl)

@[simp]
theorem edge_val (a b : Fin 4) (hab : a ≤ b) :
    (edge.{u} a b hab).edge.val = stdSimplex.edge 3 a b hab :=
  rfl

/-- The boundary of the face opposite vertex `i`, mapped into the one-skeleton
along the actual standard coface. -/
def faceBoundary (i : Fin 4) : (∂Δ[2] : SSet.{u}) ⟶ (oneSkeleton : SSet.{u}) :=
  Subcomplex.lift (∂Δ[2].ι ≫ stdSimplex.δ i) (by
    rw [← Subcomplex.image_eq_range, boundary_eq_iSup, Subcomplex.image_iSup, iSup_le_iff]
    intro j
    rw [stdSimplex.face_singleton_compl, Subcomplex.image_ofSimplex]
    exact (Δ[3] : SSet.{u}).ofSimplex_le_skeleton _ (n := 2) (by decide))

@[reassoc]
theorem faceBoundary_ι (i : Fin 4) :
    faceBoundary i ≫ oneSkeleton.ι = ∂Δ[2].ι ≫ stdSimplex.δ i :=
  Subcomplex.lift_ι _ _

/-- The edge between two ordered vertices of the face opposite `i`. -/
abbrev faceEdge (i : Fin 4) (a b : Fin 3) (hab : a ≤ b) :
    (oneSkeleton : SSet.{u}).Edge (vertex (i.succAbove a)) (vertex (i.succAbove b)) :=
  edge (i.succAbove a) (i.succAbove b) ((Fin.strictMono_succAbove i).monotone hab)

/-- Each edge restriction of a face boundary is the common one-skeleton edge
with the two endpoints selected by the two cofaces. -/
theorem faceBoundary_edge (i : Fin 4) (j : Fin 3) :
    yonedaEquiv (boundary.ι j ≫ faceBoundary i) =
      (faceEdge i (j.succAbove 0) (j.succAbove 1)
        ((Fin.strictMono_succAbove j).monotone (by decide))).edge := by
  apply Subtype.ext
  change oneSkeleton.ι.app _ (yonedaEquiv (boundary.ι j ≫ faceBoundary i)) =
    (faceEdge i (j.succAbove 0) (j.succAbove 1)
      ((Fin.strictMono_succAbove j).monotone (by decide))).edge.val
  rw [← yonedaEquiv_comp, Category.assoc, faceBoundary_ι, boundary.ι_ι_assoc]
  apply stdSimplex.ext
  intro k
  fin_cases k <;> rfl

/-- The actual boundary of face `i` of the diagram admits a triangular filler. -/
def FaceFills {Q : SSet.{u}} (x : (oneSkeleton : SSet.{u}) ⟶ Q) (i : Fin 4) : Prop :=
  ∃ t : (Δ[2] : SSet.{u}) ⟶ Q, ∂Δ[2].ι ≫ t = faceBoundary i ≫ x

/-- The comparison between a face filler and a composition triangle uses
the three edges of the given one-skeleton map. -/
theorem faceFill_iff {Q : SSet.{u}} (x : (oneSkeleton : SSet.{u}) ⟶ Q) (i : Fin 4) :
    Nonempty (Edge.CompStruct
      ((faceEdge i 0 1 (by decide)).map x)
      ((faceEdge i 1 2 (by decide)).map x)
      ((faceEdge i 0 2 (by decide)).map x)) ↔ FaceFills x i := by
  apply literalTriangle_extension_iff (faceBoundary i ≫ x)
  all_goals
    rw [← Category.assoc, yonedaEquiv_comp, faceBoundary_edge]
    rfl

/-- Cisinski 1.6.2 on an actual map from the standard tetrahedron's one-skeleton.
Fillers of the original outer face boundaries imply that the two original inner
face boundaries admit fillers simultaneously. -/
theorem commute_iff {Q : SSet.{u}} [Q.Quasicategory]
    (x : (oneSkeleton : SSet.{u}) ⟶ Q) (h₀ : FaceFills x 0) (h₃ : FaceFills x 3) :
    FaceFills x 1 ↔ FaceFills x 2 := by
  obtain ⟨t₀⟩ := (faceFill_iff x 0).mpr h₀
  obtain ⟨t₃⟩ := (faceFill_iff x 3).mpr h₃
  exact (faceFill_iff x 1).symm.trans ((tetrahedral_commute_iff t₃ t₀).trans (faceFill_iff x 2))

end LeanFormalizations.Quasicategories.TetrahedralOneSkeleton
