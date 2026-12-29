module

import RiehlVerity.InfinityCosmos.FatJoinCones

/-!
For an arbitrary parameterized arrow, pull it back along the interval
projection. Both inverse isomorphisms must retain its endpoints in order,
including for the empty diagram. The face and collapse maps below
also test the variance of the two comparisons.
-/

open CategoryTheory Enriched Limits MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.FatJoinConesTests

open InfinityCosmos InfinityCosmos.FatJoinCones SimplicialCotensor Quasicategories

noncomputable section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]
variable (K : InfinityCosmos D) (J : SSet.{v}) {A X B : D}
  (d : (Δ[1] : SSet.{v}) ⟶ sHom X A)

private theorem cone_diagram :
    let W := K.cotensor (fatJoin (𝟙_ SSet.{v}) J) A
    let z := (W.homEquiv X).symm (fatJoinProjection _ _ ≫ d)
    (K.cotensor J A).homEquiv X
        (z ≫ (coneIso K J A).inv ≫ commaP1 K (K.cotensor J A).diagonal (𝟙 _)) =
      SSet.const (d.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
  dsimp only
  rw [← coneIso_right, Iso.inv_hom_id_assoc, homEquiv_apply, eHomWhiskerRight_comp,
    eval_restrict_assoc, ← homEquiv_apply, Equiv.apply_symm_apply,
    fatJoinInr_projection_assoc, SSet.const_comp]

private theorem cocone_diagram :
    let W := K.cotensor (fatJoin J (𝟙_ SSet.{v})) A
    let z := (W.homEquiv X).symm (fatJoinProjection _ _ ≫ d)
    (K.cotensor J A).homEquiv X
        (z ≫ (coconeIso K J A).inv ≫ commaP0 K (𝟙 _) (K.cotensor J A).diagonal) =
      SSet.const (d.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  dsimp only
  rw [← coconeIso_left, Iso.inv_hom_id_assoc, homEquiv_apply, eHomWhiskerRight_comp,
    eval_restrict_assoc, ← homEquiv_apply, Equiv.apply_symm_apply,
    fatJoinInl_projection_assoc, SSet.const_comp]

private theorem restrict_cone (a : A ⟶ B) :
    let j : (Δ[0] : SSet.{v}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
    let p := (K.cotensor Δ[1] A).restrict (K.cotensor Δ[0] A) j ≫
      (K.cotensor Δ[0] A).postcompose (K.cotensor Δ[0] B) a
    (coneIso K Δ[1] A).inv ≫
        commaMap K (K.cotensor Δ[1] A).diagonal (𝟙 _) (K.cotensor Δ[0] B).diagonal (𝟙 _)
          p p a (by simp) (FatJoinCones.diagonal_naturality K a j) ≫ (coneIso K Δ[0] B).hom =
      (K.cotensor (fatJoin (𝟙_ SSet.{v}) Δ[1]) A).restrict
        (K.cotensor (fatJoin (𝟙_ SSet.{v}) Δ[0]) A) (fatJoin.map (𝟙 _) j) ≫
        (K.cotensor (fatJoin (𝟙_ SSet.{v}) Δ[0]) A).postcompose
          (K.cotensor (fatJoin (𝟙_ SSet.{v}) Δ[0]) B) a := by
  dsimp only
  rw [coneIso_naturality, Iso.inv_hom_id_assoc]

private theorem restrict_cocone (a : A ⟶ B) :
    let j : (Δ[1] : SSet.{v}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
    let p := (K.cotensor Δ[0] A).restrict (K.cotensor Δ[1] A) j ≫
      (K.cotensor Δ[1] A).postcompose (K.cotensor Δ[1] B) a
    (coconeIso K Δ[0] A).inv ≫
        commaMap K (𝟙 _) (K.cotensor Δ[0] A).diagonal (𝟙 _) (K.cotensor Δ[1] B).diagonal
          a p p (FatJoinCones.diagonal_naturality K a j) (by simp) ≫ (coconeIso K Δ[1] B).hom =
      (K.cotensor (fatJoin Δ[0] (𝟙_ SSet.{v})) A).restrict
        (K.cotensor (fatJoin Δ[1] (𝟙_ SSet.{v})) A) (fatJoin.map j (𝟙 _)) ≫
        (K.cotensor (fatJoin Δ[1] (𝟙_ SSet.{v})) A).postcompose
          (K.cotensor (fatJoin Δ[1] (𝟙_ SSet.{v})) B) a := by
  dsimp only
  rw [coconeIso_naturality, Iso.inv_hom_id_assoc]

end
end LeanFormalizations.FatJoinConesTests
