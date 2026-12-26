module

import LeanFormalizations.Quasicategories.TransposePathTransport
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
Use the nonidentity arrow of the walking isomorphism for r and its
inverse for α. Both composites are literal identity edges.
[Walking isomorphism and triangles](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CoherentIso.lean#L141-L186)
by Johns Hopkins Category Theory Seminar and Arnoud van der Leer, Apache-2.0.
[Nerve composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L238-L249)
by Joël Riou, Apache-2.0.
-/

open CategoryTheory MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.TransposePathTransportTests
open Quasicategories Quasicategories.TransposePathTransport

noncomputable section

private abbrev J := coherentIso.{0}

private instance kan : J.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
      coherentIso.rlp_terminal_from))

private abbrev r := SSet.yonedaEquiv.symm coherentIso.hom.{0}.edge
private abbrev α := SSet.yonedaEquiv.symm coherentIso.inv.{0}.edge
private abbrev a := SSet.yonedaEquiv.symm coherentIso.homInvId.{0}.simplex
private abbrev b := SSet.yonedaEquiv.symm coherentIso.invHomId.{0}.simplex
private abbrev ℓ : Δ[0] ⟶ J := SSet.const coherentIso.x₀

private def H : SSet.Homotopy (𝟙 J ≫ 𝟙 J) (𝟙 J) where
  h := fst _ _
  h₀ := by simp
  h₁ := by simp
  rel := by
    ext d x
    exact x.1.property.elim

private theorem initial :
    point (stdSimplex.δ 1 ≫ a) = ℓ ≫ family H := by
  rw [a, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.homInvId.d₁,
    Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const, family, ← curry_natural_left, point]
  change _ = curry (Δ[1] ◁ ℓ ≫ (β_ _ _).hom ≫ fst _ _)
  simp [ℓ]

/-- In every groupoid observation the two given triangles identify the
new value with inverse-prefix, old value, then r in that order. -/
theorem order {K : SSet.{0}} {t₀ t₁ s e : K _⦋0⦌}
    {p : K.Edge t₀ t₁} {q : K.Edge t₁ s} {r' : K.Edge s e}
    {old : K.Edge t₀ s} {new : K.Edge t₁ e}
    (A : p.CompStruct q old) (B : q.CompStruct r' new)
    {G : Type} [Groupoid G] (m : K ⟶ nerve G) :
    nerve.homEquiv (new.map m) =
      inv (nerve.homEquiv (p.map m)) ≫ nerve.homEquiv (old.map m) ≫
        nerve.homEquiv (r'.map m) := by
  rw [← nerve.homEquiv_comp (A.map m), ← nerve.homEquiv_comp (B.map m),
    Category.assoc, IsIso.inv_hom_id_assoc]

theorem distinct : stdSimplex.δ 1 ≫ r ≠ stdSimplex.δ 0 ≫ r := by
  rw [r, stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
    coherentIso.hom.src_eq, coherentIso.hom.tgt_eq]
  intro e
  have h := SSet.yonedaEquiv.symm.injective e
  have := congrArg (fun x : J _⦋0⦌ ↦ x.obj 0) h
  contradiction

theorem moving :
    ∃ z w : Δ[0] ⟶ overUnit (𝟙 J) (𝟙 J) r,
      value (𝟙 J) (𝟙 J) r w 1 = point (SSet.const coherentIso.x₀) ∧
      value (𝟙 J) (𝟙 J) r w 0 = point (SSet.const coherentIso.x₁) ∧
      ∀ i : Fin 2, HasSimplicialHomotopyInverse
        (cylinderMappingFiberMap (edgeSectionEvaluation (arrowEndpoints J)
          (endpoints (𝟙 J) (𝟙 J) r) i) (SSet.yonedaEquiv z) (SSet.yonedaEquiv w)) := by
  obtain ⟨z, w, _, hw, _, hw', he⟩ := transport (𝟙 J) (𝟙 J) r H H ℓ
    (by rw [r, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq,
      SSet.yonedaEquiv_symm_zero, Category.comp_id]) α a b
    (by rw [a, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.homInvId.d₂, Category.comp_id])
    (by rw [a, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.homInvId.d₀]) initial
    (by rw [b, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.invHomId.d₂, Category.comp_id])
    (by rw [b, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.invHomId.d₀])
  refine ⟨z, w, ?_, ?_, he⟩
  · rw [hw, CategoryTheory.Functor.map_id, Category.comp_id, ← initial, a,
      stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.homInvId.d₁, Edge.id_edge,
      ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  · rw [hw', b, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.invHomId.d₁, Edge.id_edge,
      ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

end

end LeanFormalizations.TransposePathTransportTests
