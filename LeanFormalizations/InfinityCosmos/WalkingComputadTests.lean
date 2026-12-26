module

import LeanFormalizations.InfinityCosmos.WalkingComputad

namespace LeanFormalizations.WalkingComputadTests

open CategoryTheory SimplexCategory WalkingAdjunction Sign
open scoped Simplicial

universe u

theorem empty (n : ℕ) (x : Vertex n) (p : Quiver.Path x x) :
    Vertex.eval p = Arrow.identity n x.sign ↔ p = .nil :=
  ⟨fun h ↦ Vertex.eval_injective (show Vertex.eval p = Vertex.eval .nil from h),
    by rintro rfl; rfl⟩

private def f : (⟨plus⟩ : Vertex 0) ⟶ (⟨minus⟩ : Vertex 0) :=
  ⟨⟨[1], by simp [Alternates, turn, level], rfl⟩, by
    rw [Arrow.atomic_iff, Arrow.isIdentity_iff]
    exact ⟨by decide, fun _ ↦ List.not_mem_nil⟩⟩

private def u : (⟨minus⟩ : Vertex 0) ⟶ (⟨plus⟩ : Vertex 0) :=
  ⟨⟨[0], by simp [Alternates, turn, level], rfl⟩, by
    rw [Arrow.atomic_iff, Arrow.isIdentity_iff]
    exact ⟨by decide, fun _ ↦ List.not_mem_nil⟩⟩

/-- Both occurrences of the interior plus sign must survive. -/
theorem repeated (p : Quiver.Path (⟨minus⟩ : Vertex 0) (⟨minus⟩ : Vertex 0)) :
    (Vertex.eval p).word = [0, 1, 0, 1, 0] ↔
      p = ((((Quiver.Path.nil.cons u).cons f).cons u).cons f) := by
  constructor
  · intro h
    apply Vertex.eval_injective
    exact Arrow.word_injective h
  · rintro rfl
    rfl

theorem composite_degeneracy :
    (f.val.act (σ (0 : Fin 2) ≫ σ (0 : Fin 1))).Atomic :=
  f.property.act _

theorem enriched {s t : Adj.{u}} {n : ℕ} (a : (s ⟶[SSet.{u}] t) _⦋n⦌) :
    ∃! p : Quiver.Path (Vertex.mk (objects s) : Vertex n) (Vertex.mk (objects t)),
      Vertex.eval p = arrows s t n a :=
  (adj_computad s t n).1 a

end LeanFormalizations.WalkingComputadTests
