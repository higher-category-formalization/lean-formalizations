module

public import LeanFormalizations.Quasicategories.OrdinalJoinCofaces
public import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
public import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexUnions
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# The horn from a standard boundary and horn

The ordered-sum comparison identifies the union of the joined boundary and
joined horn with the horn at the shifted index. This is the dual orientation
of the standard-simplex comparison in HTT Lemma 2.1.2.3.
-/

public section

open CategoryTheory Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

/-- The standard join comparison with the total dimension written as `m+n+3`. -/
@[expose]
noncomputable def standardBoundaryHornJoinIso (m n : ℕ) :
    simplicialJoin (Δ[m + 1] : SSet.{u}) Δ[n + 1] ≅ Δ[m + n + 3] :=
  simplicialJoinStdIso (m + 1) (n + 1) ≪≫
    SSet.stdSimplex.mapIso (joinLeftCofaceOrdinalIso m (n + 1))

private def leftOmittedVertex {m n : ℕ} (j : Fin (m + 2)) : Fin (m + n + 4) :=
  ⟨j.val, by have hj := j.isLt; omega⟩

/-- The omitted right vertex, counted in the joined standard simplex. -/
def standardBoundaryHornJoinIndex {m n : ℕ} (j : Fin (n + 2)) : Fin (m + n + 4) :=
  ⟨m + 2 + j.val, by have hj := j.isLt; omega⟩

/-- The shifted index adds the number of vertices in the left simplex. -/
theorem standardBoundaryHornJoinIndex_val {m n : ℕ} (j : Fin (n + 2)) :
    (standardBoundaryHornJoinIndex (m := m) j).val = m + 2 + j.val := by
  simp [standardBoundaryHornJoinIndex]

private theorem rightCofaceNormalized {m n : ℕ} (j : Fin (n + 2)) :
    tensorHomOf (𝟙 ⦋m + 1⦌) (SimplexCategory.δ j) ≫ (joinLeftCofaceOrdinalIso m (n + 1)).hom =
      (joinLeftCofaceOrdinalIso m n).hom ≫
        SimplexCategory.δ (standardBoundaryHornJoinIndex (m := m) j) := by
  rw [tensorHomOf_id_delta]
  ext k : 3
  apply Fin.ext
  change ((joinLeftCofaceOrdinalIso m (n + 1)).hom.toOrderHom
    ((⟨m + 1 + 1 + j.val, _⟩ : Fin ((m + 1) + n + 3)).succAbove k)).val =
    ((standardBoundaryHornJoinIndex (m := m) j).succAbove
      ((joinLeftCofaceOrdinalIso m n).hom.toOrderHom k)).val
  rw [joinLeftCofaceOrdinalIso_val]
  simp [Fin.succAbove, Fin.lt_def, apply_ite, standardBoundaryHornJoinIndex, joinLeftCofaceOrdinalIso_val]

private theorem range_isoHom_comp {X Y Z : SSet.{u}} (e : X ≅ Y) (f : Y ⟶ Z) :
    SSet.Subcomplex.range (e.hom ≫ f) = SSet.Subcomplex.range f := by
  rw [SSet.Subcomplex.range_comp, SSet.Subcomplex.range_eq_top, SSet.Subcomplex.image_top]

private theorem joinLeftFaceRange {m n : ℕ} (j : Fin (m + 2)) :
    SSet.Subcomplex.range
      (simplicialJoinBifunctor.map ((SSet.stdSimplex.face {j}ᶜ).ι ×ₘ 𝟙 (Δ[n + 1] : SSet.{u})) ≫
        (standardBoundaryHornJoinIso m n).hom) =
      SSet.stdSimplex.face {leftOmittedVertex (n := n) j}ᶜ := by
  let e := simplicialJoinBifunctor.mapIso
    ((SSet.stdSimplex.faceSingletonComplIso.{u} j).prod (Iso.refl (Δ[n + 1] : SSet.{u})))
  let f := simplicialJoinBifunctor.map
      ((SSet.stdSimplex.face {j}ᶜ).ι ×ₘ 𝟙 (Δ[n + 1] : SSet.{u}))
  have hf : e.hom ≫ f = simplicialJoinBifunctor.map (SSet.stdSimplex.δ j ×ₘ 𝟙 Δ[n + 1]) := by
    change simplicialJoinBifunctor.map ((SSet.stdSimplex.faceSingletonComplIso j).hom ×ₘ 𝟙 Δ[n + 1]) ≫
      f = _
    dsimp only [f]
    rw [← Functor.map_comp, prod_comp]
    change simplicialJoinBifunctor.map
        (((SSet.stdSimplex.faceSingletonComplIso j).hom ≫ (SSet.stdSimplex.face {j}ᶜ).ι) ×ₘ
          (𝟙 Δ[n + 1] ≫ 𝟙 Δ[n + 1])) = _
    rw [SSet.stdSimplex.faceSingletonComplIso_hom_ι, Category.id_comp]
  have hn :
      simplicialJoinBifunctor.map (SSet.stdSimplex.{u}.δ j ×ₘ 𝟙 Δ[n + 1]) ≫
        (simplicialJoinStdIso (m + 1) (n + 1)).hom =
      (simplicialJoinStdIso m (n + 1)).hom ≫
        SSet.stdSimplex.map (tensorHomOf (SimplexCategory.δ j) (𝟙 ⦋n + 1⦌)) := by
    have hId : SSet.stdSimplex.{u}.map (𝟙 ⦋n + 1⦌) = 𝟙 Δ[n + 1] :=
      SSet.stdSimplex.map_id _
    rw [← hId]
    exact simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ j) (𝟙 ⦋n + 1⦌)
  change SSet.Subcomplex.range (f ≫ (standardBoundaryHornJoinIso m n).hom) = _
  calc
    _ = SSet.Subcomplex.range ((e.hom ≫ f) ≫ (standardBoundaryHornJoinIso m n).hom) := by
      rw [Category.assoc, range_isoHom_comp]
    _ = SSet.stdSimplex.face {leftOmittedVertex (n := n) j}ᶜ := by
      rw [hf]
      simp only [standardBoundaryHornJoinIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
        hn]
      rw [Category.assoc, ← Functor.map_comp, tensorHomOf_delta_id, range_isoHom_comp]
      exact SSet.stdSimplex.range_δ (leftOmittedVertex (n := n) j)

/-- A joined right coface omits the vertex shifted by the size of the left simplex. -/
theorem joinRightFaceRange {m n : ℕ} (j : Fin (n + 2)) :
    SSet.Subcomplex.range
      (simplicialJoinBifunctor.map (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ (SSet.stdSimplex.face {j}ᶜ).ι) ≫
        (standardBoundaryHornJoinIso m n).hom) =
      SSet.stdSimplex.face {standardBoundaryHornJoinIndex (m := m) j}ᶜ := by
  let e := simplicialJoinBifunctor.mapIso
    ((Iso.refl (Δ[m + 1] : SSet.{u})).prod (SSet.stdSimplex.faceSingletonComplIso.{u} j))
  let f := simplicialJoinBifunctor.map
      (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ (SSet.stdSimplex.face {j}ᶜ).ι)
  have hf : e.hom ≫ f = simplicialJoinBifunctor.map (𝟙 Δ[m + 1] ×ₘ SSet.stdSimplex.δ j) := by
    change simplicialJoinBifunctor.map (𝟙 Δ[m + 1] ×ₘ (SSet.stdSimplex.faceSingletonComplIso j).hom) ≫
      f = _
    dsimp only [f]
    rw [← Functor.map_comp, prod_comp]
    change simplicialJoinBifunctor.map
        ((𝟙 Δ[m + 1] ≫ 𝟙 Δ[m + 1]) ×ₘ
          ((SSet.stdSimplex.faceSingletonComplIso j).hom ≫ (SSet.stdSimplex.face {j}ᶜ).ι)) = _
    rw [SSet.stdSimplex.faceSingletonComplIso_hom_ι, Category.id_comp]
  have hn :
      simplicialJoinBifunctor.map (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ SSet.stdSimplex.δ j) ≫
        (simplicialJoinStdIso (m + 1) (n + 1)).hom =
      (simplicialJoinStdIso (m + 1) n).hom ≫
        SSet.stdSimplex.map (tensorHomOf (𝟙 ⦋m + 1⦌) (SimplexCategory.δ j)) := by
    have hId : SSet.stdSimplex.{u}.map (𝟙 ⦋m + 1⦌) = 𝟙 Δ[m + 1] :=
      SSet.stdSimplex.map_id _
    rw [← hId]
    exact simplicialJoinStdIso_naturality.{u} (𝟙 ⦋m + 1⦌) (SimplexCategory.δ j)
  change SSet.Subcomplex.range (f ≫ (standardBoundaryHornJoinIso m n).hom) = _
  calc
    _ = SSet.Subcomplex.range ((e.hom ≫ f) ≫ (standardBoundaryHornJoinIso m n).hom) := by
      rw [Category.assoc, range_isoHom_comp]
    _ = SSet.stdSimplex.face {standardBoundaryHornJoinIndex (m := m) j}ᶜ := by
      rw [hf]
      simp only [standardBoundaryHornJoinIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
        hn]
      rw [Category.assoc, ← Functor.map_comp, rightCofaceNormalized, range_isoHom_comp,
        Functor.map_comp, ← Functor.mapIso_hom, range_isoHom_comp]
      exact SSet.stdSimplex.range_δ (standardBoundaryHornJoinIndex (m := m) j)

private theorem leftFaces_sup_rightFaces {m n : ℕ} (i : Fin (n + 2)) :
    (⨆ j : Fin (m + 2), SSet.stdSimplex.face.{u} {leftOmittedVertex (n := n) j}ᶜ) ⊔
      (⨆ j : ({i}ᶜ : Set (Fin (n + 2))), SSet.stdSimplex.face
        {standardBoundaryHornJoinIndex (m := m) j.val}ᶜ) =
      SSet.horn (m + n + 3) (standardBoundaryHornJoinIndex (m := m) i) := by
  apply le_antisymm
  · refine sup_le (iSup_le fun j ↦ SSet.face_le_horn _ _ ?_)
      (iSup_le fun j ↦ SSet.face_le_horn _ _ ?_)
    · intro h
      have hv := congrArg Fin.val h
      have hj := j.isLt
      simp only [leftOmittedVertex, standardBoundaryHornJoinIndex] at hv
      omega
    · intro h
      apply j.property
      apply Fin.ext
      have hv := congrArg Fin.val h
      simp only [standardBoundaryHornJoinIndex] at hv
      omega
  · rw [SSet.horn_eq_iSup]
    apply iSup_le
    rintro ⟨j, hj⟩
    change j ≠ standardBoundaryHornJoinIndex (m := m) i at hj
    change SSet.stdSimplex.face {j}ᶜ ≤ _
    by_cases h : j.val < m + 2
    · exact le_sup_of_le_left (le_iSup
        (fun k : Fin (m + 2) ↦ SSet.stdSimplex.face {leftOmittedVertex (n := n) k}ᶜ) ⟨j.val, h⟩)
    · let k : Fin (n + 2) := ⟨j.val - (m + 2), by have hjlt := j.isLt; omega⟩
      have hk : standardBoundaryHornJoinIndex (m := m) k = j := by
        apply Fin.ext
        simp only [standardBoundaryHornJoinIndex, k]
        omega
      have hki : k ≠ i := by
        intro he
        exact hj (by rw [← hk, he])
      rw [← hk]
      exact le_sup_of_le_right (le_iSup
        (fun l : ({i}ᶜ : Set (Fin (n + 2))) ↦
          SSet.stdSimplex.face {standardBoundaryHornJoinIndex (m := m) l.val}ᶜ) ⟨k, hki⟩)

/-- Under the ordered-sum comparison, the union of the actual joined boundary
and joined horn images is the horn with omitted vertex in the right block. -/
theorem standardBoundaryHornJoin_range_sup {m n : ℕ} (i : Fin (n + 2)) :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map ((SSet.boundary (m + 1)).ι ×ₘ 𝟙 (Δ[n + 1] : SSet.{u})) ≫
          (standardBoundaryHornJoinIso m n).hom) ⊔
      SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ (SSet.horn (n + 1) i).ι) ≫
          (standardBoundaryHornJoinIso m n).hom) =
      SSet.horn (m + n + 3) (standardBoundaryHornJoinIndex (m := m) i) := by
  let : Nonempty ({i}ᶜ : Set (Fin (n + 2))) :=
    let ⟨j, hj⟩ := exists_ne i
    ⟨⟨j, hj⟩⟩
  rw [SSet.Subcomplex.range_comp, SSet.boundary_eq_iSup, simplicialJoin_range_iSup_left,
    SSet.Subcomplex.image_iSup, SSet.Subcomplex.range_comp, SSet.horn_eq_iSup,
    simplicialJoin_range_iSup_right, SSet.Subcomplex.image_iSup]
  simp only [← SSet.Subcomplex.range_comp, joinLeftFaceRange, joinRightFaceRange]
  exact leftFaces_sup_rightFaces i

end LeanFormalizations.Quasicategories
