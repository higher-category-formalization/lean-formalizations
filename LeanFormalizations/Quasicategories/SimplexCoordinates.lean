module

public import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
public import Mathlib.AlgebraicTopology.SimplicialSet.Path

/-!
# Computing a simplex map from labels on the vertices

A label function into `[n]` comes from a simplicial map if and only if its labels
increase weakly along every edge. Its value on each simplex is computed one
coordinate at a time. This is the coordinate calculation for maps of the beads
in [HHR §6.1](https://arxiv.org/pdf/2111.00069v2#page=34), before fixing any
necklace shapes or marked ends.
-/

@[expose] public section
open CategoryTheory Opposite SSet
open scoped Simplicial
universe u
namespace LeanFormalizations.Quasicategories.SimplexCoordinate

variable {X Y : SSet.{u}} {n k m : ℕ}

/-- The selected vertex of the original simplex, including its degeneracies. -/
abbrev vertex (a : X _⦋k⦌) (i : Fin (k + 1)) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op a

theorem vertex_pull (a : X _⦋k⦌) (h : ⦋m⦌ ⟶ ⦋k⦌) (i : Fin (m + 1)) :
    vertex (X.map h.op a) i = vertex a (h.toOrderHom i) := X.spine_map_vertex k a h i

theorem vertex_zero (a : X _⦋0⦌) : vertex a 0 = a := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  simp only [vertex, h, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

/-- The image label at a vertex. -/
def label (f : X ⟶ Δ[n]) (a : X _⦋0⦌) := stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) a)

theorem coordinate (f : X ⟶ Δ[n]) (a : X _⦋k⦌) (i : Fin (k + 1)) :
    f.app (op ⦋k⦌) a i = label f (vertex a i) := by
  simp only [label, vertex, NatTrans.naturality_apply]; rfl

/-- Only inequalities on actual directed 1-simplices are required. -/
abbrev Labels (X : SSet.{u}) (n : ℕ) := {v : X _⦋0⦌ → Fin (n + 1) // ∀ a : X _⦋1⦌, v (vertex a 0) ≤ v (vertex a 1)}

def labels (f : X ⟶ Δ[n]) : Labels X n := ⟨label f, fun a ↦ by
  rw [← coordinate, ← coordinate]
  exact stdSimplex.monotone_apply _ (by decide : (0 : Fin 2) ≤ 1)⟩

/-- Restricting to the edge `i → j` compares the two labels without any horn-filling assumption. -/
theorem monotone_on (v : Labels X n) (a : X _⦋k⦌) : Monotone (fun i ↦ v.val (vertex a i)) := by
  intro i j hij
  let h := SimplexCategory.mkOfLe i j hij
  have e := v.property (X.map h.op a)
  rw [vertex_pull, vertex_pull] at e
  exact e

/-- The monotone ordinal tuple on one simplex. -/
def tuple (v : Labels X n) (a : X _⦋k⦌) : (Δ[n] : SSet.{u}) _⦋k⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun i ↦ v.val (vertex a i), monotone_on v a⟩)

/-- Reconstruct the map on the original simplicial set; a higher simplex has no extra choice. -/
def assemble (v : Labels X n) : X ⟶ Δ[n] where
  app := fun ⟨⟨k⟩⟩ ↦ ↾fun a ↦ tuple v a
  naturality := by
    rintro ⟨⟨d⟩⟩ ⟨⟨e⟩⟩ h
    apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.ext; intro i
    exact congrArg v.val (vertex_pull a h.unop i)

theorem assemble_coordinate (v : Labels X n) (a : X _⦋k⦌) (i : Fin (k + 1)) :
    (assemble v).app (op ⦋k⦌) a i = v.val (vertex a i) := rfl

theorem label_assemble (v : Labels X n) (a : X _⦋0⦌) : label (assemble v) a = v.val a :=
  (assemble_coordinate v a 0).trans (congrArg v.val (vertex_zero a))

/-- The equivalence uses equality of all vertex images for uniqueness and the edge test for existence. -/
def labelEquiv (X : SSet.{u}) (n : ℕ) : (X ⟶ Δ[n]) ≃ Labels X n where
  toFun := labels
  invFun := assemble
  left_inv f := by
    apply stdSimplex_hom_ext_on_vertices; intro a
    exact stdSimplex.obj₀Equiv.injective (label_assemble _ a)
  right_inv v := Subtype.ext (funext (label_assemble v))

theorem label_pre (h : Y ⟶ X) (f : X ⟶ Δ[n]) (a : Y _⦋0⦌) : label (h ≫ f) a = label f (h.app _ a) := rfl

theorem label_post (f : X ⟶ Δ[m]) (h : ⦋m⦌ ⟶ ⦋n⦌) (a : X _⦋0⦌) :
    label (f ≫ stdSimplex.map h) a = h.toOrderHom (label f a) := rfl

/-- Pull labels back on the actual vertices. Naturality along each endpoint preserves admissibility. -/
def pullLabels (h : Y ⟶ X) (v : Labels X n) : Labels Y n := ⟨fun a ↦ v.val (h.app _ a), fun e ↦ by
  change v.val (h.app _ (vertex e 0)) ≤ v.val (h.app _ (vertex e 1))
  simp only [vertex, NatTrans.naturality_apply]; exact v.property (h.app _ e)⟩

/-- An ordinal operator may identify labels as well as insert new values. -/
def mapLabels (θ : ⦋m⦌ ⟶ ⦋n⦌) (v : Labels X m) : Labels X n :=
  ⟨fun a ↦ θ.toOrderHom (v.val a), fun e ↦ θ.toOrderHom.monotone (v.property e)⟩

theorem assemble_pull (h : Y ⟶ X) (v : Labels X n) : assemble (pullLabels h v) = h ≫ assemble v := by
  apply (labelEquiv Y n).injective; apply Subtype.ext; funext a
  exact (label_assemble _ _).trans ((label_assemble v (h.app _ a)).symm.trans (label_pre h _ a).symm)

theorem assemble_map (θ : ⦋m⦌ ⟶ ⦋n⦌) (v : Labels X m) : assemble (mapLabels θ v) = assemble v ≫ stdSimplex.map θ := by
  apply (labelEquiv X n).injective; apply Subtype.ext; funext a
  exact (label_assemble _ _).trans ((congrArg θ.toOrderHom (label_assemble v a)).symm.trans (label_post _ θ a).symm)

end LeanFormalizations.Quasicategories.SimplexCoordinate
