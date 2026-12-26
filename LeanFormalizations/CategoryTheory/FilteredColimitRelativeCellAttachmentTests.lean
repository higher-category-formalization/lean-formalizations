module

import LeanFormalizations.CategoryTheory.FilteredColimitRelativeCellAttachment
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

open CategoryTheory Limits Opposite SmallObject SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.CategoryTheory.RelativeCellAttachmentTests

noncomputable section

private abbrev HornIndex := ULift.{u} (Σ n : ℕ, { k : Fin (n + 2) // 0 < k })

private abbrev hornCell (i : HornIndex.{u}) :
    (Λ[i.down.1 + 1, i.down.2.1] : SSet.{u}) ⟶ Δ[i.down.1 + 1] :=
  (horn _ _).ι

-- The target of an arrow in this diagram is free to vary with j.
example {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ Arrow SSet.{u}}
    {c : Cocone F} (hc : IsColimit c) : IsColimit ((SmallObject.functor hornCell.{u}).mapCocone c) := by
  let : PreservesColimitsOfShape J (SmallObject.functor hornCell.{u}) :=
    preservesColimitsOfShape_relativeCellAttachment (J := J) hornCell.{u}
  exact isColimitOfPreserves _ hc

-- For the terminal vertex of Δ[1], the constant edge and the nondegenerate
-- edge restrict to the same vertex. They index different attached cells.
private abbrev f (_ : Unit) : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
private abbrev p := Arrow.mk (f ())
private abbrev last : (Δ[1] : SSet.{0}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
private def repeatVertex : Arrow.mk (f ()) ⟶ p :=
  Arrow.homMk (𝟙 _) last (by simp [p, last, f, stdSimplex.δ_zero_eq_const])

example : relativeCell f repeatVertex ≠ relativeCell f (𝟙 p) := by
  intro h
  have hb := congrArg (· ≫ πFunctorObj f p.hom) h
  rw [relativeCell_projection, relativeCell_projection] at hb
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app hb (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 0)
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg stdSimplex.obj₀Equiv e)

-- Move the target from the walking edge to the last face of the triangle.
-- The transported cell is the specified cell of the composite square, not
-- just some extension with the same boundary. Its bottom vertex moves to 2.
example :
    let r := stdSimplex.{0}.δ (0 : Fin 3)
    let q := Arrow.mk (f () ≫ r)
    let τ : p ⟶ q := Arrow.homMk (𝟙 _) r (by simp [p, q])
    let c := relativeCell f repeatVertex ≫ functorMap f τ
    c = relativeCell f (repeatVertex ≫ τ) ∧
      stdSimplex.obj₀Equiv ((c ≫ πFunctorObj f q.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = 2 ∧
      (relativeCell f (𝟙 p) ≫ functorMap f τ) ≫ πFunctorObj f q.hom = r := by
  intro r q τ c
  change relativeCell f repeatVertex ≫ functorMap f τ = _ ∧ _ ∧ _
  refine ⟨relativeCell_naturality f repeatVertex τ, ?_, ?_⟩
  · dsimp only [c]
    rw [relativeCell_naturality, relativeCell_projection]
    rfl
  · rw [relativeCell_naturality, relativeCell_projection]
    change (𝟙 _) ≫ r = r
    exact Category.id_comp _

#print axioms relativeCell
#print axioms relativeCell_boundary
#print axioms relativeCell_projection
#print axioms relativeCell_naturality
#print axioms preservesColimitsOfShape_relativeCellAttachment

end

end LeanFormalizations.CategoryTheory.RelativeCellAttachmentTests
