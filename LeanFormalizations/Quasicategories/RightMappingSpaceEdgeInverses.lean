module

public import LeanFormalizations.Quasicategories.RightMappingSpaceHorns
public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Inverse edges in right mapping simplicial sets

A right 2-horn with an identity diagonal gives a left inverse to an
edge. Applying this again to the new edge and calculating in the
two-truncated homotopy category gives the other composition triangle.
Invertible edges are used in the Kan characterization of Lurie,
*Higher Topos Theory*, Proposition 1.2.5.1.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem exists_leftInverse_of_rightHorn₂₂ {X : SSet.{u}} {a b : X _⦋0⦌}
    (fill : ∀ f : (Λ[2, (2 : Fin 3)] : SSet.{u}) ⟶ X,
      ∃ s : (Δ[2] : SSet.{u}) ⟶ X, (SSet.horn 2 (2 : Fin 3)).ι ≫ s = f)
    (f : SSet.Edge a b) :
    Nonempty (Σ g : SSet.Edge b a, SSet.Edge.CompStruct g f (SSet.Edge.id b)) := by
  open SSet in
  obtain ⟨σ, hσ₁, hσ₂⟩ := horn₂₂.isPushout.exists_desc
    (yonedaEquiv.symm (SSet.Edge.id b).edge) (yonedaEquiv.symm f.edge)
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.Edge.tgt_eq,
        stdSimplex.δ_comp_yonedaEquiv_symm, SSet.Edge.tgt_eq])
  obtain ⟨s, hs⟩ := fill σ
  have hs₀ : SSet.stdSimplex.δ 0 ≫ s = SSet.yonedaEquiv.symm f.edge := by
    simp [← hσ₂, hs.symm]
  have hs₁ : SSet.stdSimplex.δ 1 ≫ s = SSet.yonedaEquiv.symm (SSet.Edge.id b).edge := by
    rw [← hσ₁, ← hs, ← Category.assoc, SSet.horn.ι_ι]
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective s
  have dsrc :
      SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) := by
    simp only [CosimplicialObject.δ, ← Functor.map_comp]
    exact congrArg SSet.stdSimplex.map (by decide)
  have dtgt :
      SSet.stdSimplex.{u}.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) := by
    simp only [CosimplicialObject.δ, ← Functor.map_comp]
    exact congrArg SSet.stdSimplex.map (by decide)
  let g : SSet.Edge b a := SSet.Edge.mk (X.δ 2 s)
    (SSet.yonedaEquiv.symm.injective (by
      rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, ← SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        ← Category.assoc, dsrc, Category.assoc, hs₁,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.Edge.src_eq]))
    (SSet.yonedaEquiv.symm.injective (by
      rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, ← SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        ← Category.assoc, dtgt, Category.assoc, hs₀]
      simp))
  exact ⟨⟨g, SSet.Edge.CompStruct.mk s rfl
    (SSet.yonedaEquiv.symm.injective (by simpa [SSet.stdSimplex.δ_comp_yonedaEquiv_symm] using hs₀))
    (SSet.yonedaEquiv.symm.injective (by simpa [SSet.stdSimplex.δ_comp_yonedaEquiv_symm] using hs₁))⟩⟩

open SSet.Truncated.HomotopyCategory₂ in
private theorem rightMappingSpace_edgeHasInverse {X : SSet.{u}} [X.Quasicategory]
    (x y : X _⦋0⦌) {a b : (rightMappingSpace x y) _⦋0⦌} (f : SSet.Edge a b) :
    Nonempty f.InvStruct := by
  let fill := rightMappingSpace_rightHornFilling x y (n := 1) (i := (2 : Fin 3)) (by decide)
  obtain ⟨g, gf⟩ := exists_leftInverse_of_rightHorn₂₂ fill f
  obtain ⟨h, hg⟩ := exists_leftInverse_of_rightHorn₂₂ fill g
  have e₁ : homMk g.toTruncated ≫ homMk f.toTruncated = 𝟙 _ := by
    change _ = homMk (SSet.Edge.id b).toTruncated
    exact gf.toTruncated.homotopyCategory₂_fac
  have e₂ : homMk h.toTruncated ≫ homMk g.toTruncated = 𝟙 _ := by
    change _ = homMk (SSet.Edge.id a).toTruncated
    exact hg.toTruncated.homotopyCategory₂_fac
  have eh : homMk f.toTruncated = homMk h.toTruncated := calc
    _ = (homMk h.toTruncated ≫ homMk g.toTruncated) ≫ homMk f.toTruncated := by
      rw [e₂, Category.id_comp]
    _ = _ := by rw [Category.assoc, e₁, Category.comp_id]
  have e₃ : homMk f.toTruncated ≫ homMk g.toTruncated = homMk (SSet.Edge.id a).toTruncated := by
    rw [eh, e₂, SSet.Edge.toTruncated_id, homMk_id]
  exact ⟨⟨g, SSet.Edge.CompStruct.ofTruncated
    (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac e₃), gf⟩⟩

/-- Every edge in the right mapping simplicial set admits an inverse with both
composition triangles. -/
noncomputable def rightMappingSpaceEdgeInvStruct {X : SSet.{u}} [X.Quasicategory]
    (x y : X _⦋0⦌) {a b : (rightMappingSpace x y) _⦋0⦌} (f : SSet.Edge a b) :
    f.InvStruct :=
  (rightMappingSpace_edgeHasInverse x y f).some

end LeanFormalizations.Quasicategories
