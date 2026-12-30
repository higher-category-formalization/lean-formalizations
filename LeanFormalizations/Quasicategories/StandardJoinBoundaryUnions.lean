module

public import LeanFormalizations.Quasicategories.OrdinalJoinCofaces
public import LeanFormalizations.Quasicategories.SimplicialJoinAugmentedStandards
public import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexUnions
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Boundaries and horns of the join of standard simplices

Cisinski Proposition 3.4.17 identifies three unions of joined subcomplexes
under the standard ordinal-sum isomorphism. The boundary factors can have
dimension zero, in which case joining with the boundary retains the other
factor via the corresponding block inclusion.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

private theorem leftVertex_val {m n : ℕ} (i : Fin (m + 1)) :
    ((inl' ⦋m⦌ ⦋n⦌).toOrderHom i).val = i.val :=
  congrArg Fin.val (inl'_eval ⦋m⦌ ⦋n⦌ i)

private theorem rightVertex_val {m n : ℕ} (i : Fin (n + 1)) :
    ((inr' ⦋m⦌ ⦋n⦌).toOrderHom i).val = m + 1 + i.val :=
  congrArg Fin.val (inr'_eval ⦋m⦌ ⦋n⦌ i)

private theorem coface_val {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    ((SimplexCategory.δ i).toOrderHom j).val = if j.val < i.val then j.val else j.val + 1 := by
  change (i.succAbove j).val = _
  simp [Fin.succAbove, Fin.lt_def, apply_ite]

private theorem range_stdMap_coface {d n : ℕ} (hd : d = n)
    (f : ⦋d⦌ ⟶ ⦋n + 1⦌) (i : Fin (n + 2))
    (h : ∀ j, (f.toOrderHom j).val = if j.val < i.val then j.val else j.val + 1) :
    SSet.Subcomplex.range (SSet.stdSimplex.{u}.map f) = SSet.stdSimplex.face {i}ᶜ := by
  subst d
  have hf : f = SimplexCategory.δ i := by
    ext j : 3
    exact Fin.ext ((h j).trans (coface_val i j).symm)
  rw [hf]
  exact SSet.stdSimplex.range_δ i

private theorem range_precomp_iso {X Y Z : SSet.{u}} (e : X ≅ Y) (f : Y ⟶ Z) :
    SSet.Subcomplex.range (e.hom ≫ f) = SSet.Subcomplex.range f := by
  rw [SSet.Subcomplex.range_comp, SSet.Subcomplex.range_eq_top, SSet.Subcomplex.image_top]

private theorem range_join_map_prodIso {P Q R : SSet.{u} × SSet.{u}} (e : P ≅ Q)
    (f : Q ⟶ R) {T : SSet.{u}} (g : simplicialJoinBifunctor.obj R ⟶ T) :
    SSet.Subcomplex.range (simplicialJoinBifunctor.map f ≫ g) =
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (e.hom ≫ f) ≫ g) := by
  rw [CategoryTheory.Functor.map_comp, Category.assoc]
  exact (range_precomp_iso (simplicialJoinBifunctor.mapIso e) _).symm

private noncomputable def initialFaceZero (i : Fin 1) :
    (⊥_ SSet.{u}) ≅ (SSet.stdSimplex.face {i}ᶜ : SSet.{u}) :=
  initialIsInitial.uniqueUpToIso (by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [show ({0}ᶜ : Finset (Fin 1)) = ∅ by decide, SSet.stdSimplex.face_empty]
    exact SSet.Subcomplex.isInitialBot)

private theorem initialFaceZero_hom_ι (i : Fin 1) :
    (initialFaceZero.{u} i).hom ≫ (SSet.stdSimplex.face {i}ᶜ).ι = initial.to (Δ[0] : SSet.{u}) :=
  initialIsInitial.hom_ext _ _

private theorem leftCoface_range {m n : ℕ} (i : Fin (m + 1)) :
    SSet.Subcomplex.range
      (simplicialJoinBifunctor.map ((SSet.stdSimplex.face {i}ᶜ).ι ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫
        (simplicialJoinStdIso m n).hom) =
      SSet.stdSimplex.face {(inl' ⦋m⦌ ⦋n⦌).toOrderHom i}ᶜ := by
  cases m with
  | zero =>
    rw [range_join_map_prodIso ((initialFaceZero i).prod (Iso.refl _))]
    simp only [Iso.prod_hom, prod_comp, Iso.refl_hom, Category.id_comp]
    rw [initialFaceZero_hom_ι.{u} i]
    have he := simplicialJoinStdIso_naturality_empty_left.{u} 0 (𝟙 ⦋n⦌)
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at he
    rw [he, range_precomp_iso]
    apply range_stdMap_coface (Nat.zero_add n).symm
    intro j
    simp [rightVertex_val, leftVertex_val, Nat.one_add]
  | succ m =>
    rw [range_join_map_prodIso ((SSet.stdSimplex.faceSingletonComplIso i).prod (Iso.refl _))]
    simp only [Iso.prod_hom, prod_comp, Iso.refl_hom, Category.id_comp,
      SSet.stdSimplex.faceSingletonComplIso_hom_ι]
    have he := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋n⦌)
    rw [CategoryTheory.Functor.map_id] at he
    change simplicialJoinBifunctor.map (SSet.stdSimplex.δ i ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫
        (simplicialJoinStdIso (m + 1) n).hom = _ at he
    rw [he, range_precomp_iso]
    apply range_stdMap_coface (by omega : m + n + 1 = (m + 1) + n)
    intro j
    have h := congrArg (fun f : tensorObjOf ⦋m⦌ ⦋n⦌ ⟶ ⦋m + n + 2⦌ ↦
      (f.toOrderHom j).val) (tensorHomOf_delta_id (n := n) i)
    simpa only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      joinLeftCofaceOrdinalIso_val, coface_val, leftVertex_val] using h

private theorem rightCoface_range {m n : ℕ} (i : Fin (n + 1)) :
    SSet.Subcomplex.range
      (simplicialJoinBifunctor.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ (SSet.stdSimplex.face {i}ᶜ).ι) ≫
        (simplicialJoinStdIso m n).hom) =
      SSet.stdSimplex.face {(inr' ⦋m⦌ ⦋n⦌).toOrderHom i}ᶜ := by
  cases n with
  | zero =>
    rw [range_join_map_prodIso ((Iso.refl _).prod (initialFaceZero i))]
    simp only [Iso.prod_hom, prod_comp, Iso.refl_hom, Category.id_comp]
    rw [initialFaceZero_hom_ι.{u} i]
    have he := simplicialJoinStdIso_naturality_empty_right.{u} (𝟙 ⦋m⦌) 0
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at he
    rw [he, range_precomp_iso]
    apply range_stdMap_coface (rfl : m = m + 0)
    intro j
    have hj : j.val < m + 1 := j.isLt
    simp [leftVertex_val, rightVertex_val, hj]
  | succ n =>
    rw [range_join_map_prodIso ((Iso.refl _).prod (SSet.stdSimplex.faceSingletonComplIso i))]
    simp only [Iso.prod_hom, prod_comp, Iso.refl_hom, Category.id_comp,
      SSet.stdSimplex.faceSingletonComplIso_hom_ι]
    have he := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋m⦌) (SimplexCategory.δ i)
    rw [CategoryTheory.Functor.map_id] at he
    change simplicialJoinBifunctor.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ SSet.stdSimplex.δ i) ≫
        (simplicialJoinStdIso m (n + 1)).hom = _ at he
    rw [he, range_precomp_iso, tensorHomOf_id_delta]
    change SSet.Subcomplex.range (SSet.stdSimplex.{u}.δ _) = _
    rw [SSet.stdSimplex.range_δ]
    have hi : (⟨m + 1 + i.val, by have := i.isLt; omega⟩ : Fin (m + n + 3)) =
        (inr' ⦋m⦌ ⦋n + 1⦌).toOrderHom i :=
      Fin.ext (rightVertex_val (m := m) i).symm
    rw [hi]

private theorem leftCofaces_range {m n : ℕ} {ι : Type*} [Nonempty ι] (v : ι → Fin (m + 1)) :
    SSet.Subcomplex.range
      (simplicialJoinBifunctor.map
          ((⨆ i, SSet.stdSimplex.face {v i}ᶜ).ι ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫
        (simplicialJoinStdIso m n).hom) =
      ⨆ i, SSet.stdSimplex.face {(inl' ⦋m⦌ ⦋n⦌).toOrderHom (v i)}ᶜ := by
  rw [SSet.Subcomplex.range_comp, simplicialJoin_range_iSup_left, SSet.Subcomplex.image_iSup]
  simp only [← SSet.Subcomplex.range_comp, leftCoface_range]

private theorem rightCofaces_range {m n : ℕ} {ι : Type*} [Nonempty ι] (v : ι → Fin (n + 1)) :
    SSet.Subcomplex.range
      (simplicialJoinBifunctor.map
          (𝟙 (Δ[m] : SSet.{u}) ×ₘ (⨆ i, SSet.stdSimplex.face {v i}ᶜ).ι) ≫
        (simplicialJoinStdIso m n).hom) =
      ⨆ i, SSet.stdSimplex.face {(inr' ⦋m⦌ ⦋n⦌).toOrderHom (v i)}ᶜ := by
  rw [SSet.Subcomplex.range_comp, simplicialJoin_range_iSup_right, SSet.Subcomplex.image_iSup]
  simp only [← SSet.Subcomplex.range_comp, rightCoface_range]

private theorem joinedVertex_cases {m n : ℕ} (j : Fin (m + n + 2)) :
    (∃ i : Fin (m + 1), (inl' ⦋m⦌ ⦋n⦌).toOrderHom i = j) ∨
      (∃ i : Fin (n + 1), (inr' ⦋m⦌ ⦋n⦌).toOrderHom i = j) := by
  by_cases hj : j.val < m + 1
  · exact Or.inl ⟨⟨j.val, hj⟩, Fin.ext (leftVertex_val _)⟩
  · have hj' := j.isLt
    refine Or.inr ⟨⟨j.val - (m + 1), by omega⟩, Fin.ext ?_⟩
    rw [rightVertex_val]
    dsimp only
    omega

/-- The two joined boundary images form the boundary of the joined simplex. -/
theorem simplicialJoinStd_boundary_boundary (m n : ℕ) :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map ((SSet.boundary m).ι ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫
          (simplicialJoinStdIso m n).hom) ⊔
      SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ (SSet.boundary n).ι) ≫
          (simplicialJoinStdIso m n).hom) =
      SSet.boundary (m + n + 1) := by
  rw [SSet.boundary_eq_iSup m, SSet.boundary_eq_iSup n, leftCofaces_range, rightCofaces_range]
  apply le_antisymm
  · exact sup_le (iSup_le fun _ ↦ SSet.face_singleton_compl_le_boundary _)
      (iSup_le fun _ ↦ SSet.face_singleton_compl_le_boundary _)
  · rw [SSet.boundary_eq_iSup]
    apply iSup_le
    intro j
    rcases joinedVertex_cases (m := m) (n := n) j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact le_sup_of_le_left (le_iSup
        (fun j : Fin (m + 1) ↦ SSet.stdSimplex.face {(inl' ⦋m⦌ ⦋n⦌).toOrderHom j}ᶜ) i)
    · exact le_sup_of_le_right (le_iSup
        (fun j : Fin (n + 1) ↦ SSet.stdSimplex.face {(inr' ⦋m⦌ ⦋n⦌).toOrderHom j}ᶜ) i)

/-- The left horn and the right boundary form the horn omitting the vertex in the left block. -/
theorem simplicialJoinStd_horn_boundary {m n : ℕ} (k : Fin (m + 2)) :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map ((SSet.horn (m + 1) k).ι ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫
          (simplicialJoinStdIso (m + 1) n).hom) ⊔
      SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ (SSet.boundary n).ι) ≫
          (simplicialJoinStdIso (m + 1) n).hom) =
      SSet.horn ((m + 1) + n + 1) ((inl' ⦋m + 1⦌ ⦋n⦌).toOrderHom k) := by
  let : Nonempty ({k}ᶜ : Set (Fin (m + 2))) :=
    let ⟨i, hi⟩ := exists_ne k
    ⟨⟨i, hi⟩⟩
  rw [SSet.horn_eq_iSup (m + 1) k, SSet.boundary_eq_iSup n, leftCofaces_range, rightCofaces_range]
  apply le_antisymm
  · refine sup_le (iSup_le fun i ↦ SSet.face_le_horn _ _ ?_)
      (iSup_le fun i ↦ SSet.face_le_horn _ _ ?_)
    · intro h
      exact i.property (Fin.ext (by simpa only [leftVertex_val] using congrArg Fin.val h))
    · intro h
      have hv := congrArg Fin.val h
      simp only [leftVertex_val, rightVertex_val] at hv
      have hk := k.isLt
      omega
  · rw [SSet.horn_eq_iSup]
    apply iSup_le
    rintro ⟨j, hj⟩
    rcases joinedVertex_cases (m := m + 1) (n := n) j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact le_sup_of_le_left (le_iSup
        (fun j : ({k}ᶜ : Set (Fin (m + 2))) ↦
          SSet.stdSimplex.face {(inl' ⦋m + 1⦌ ⦋n⦌).toOrderHom j.val}ᶜ)
        ⟨i, fun h ↦ hj (congrArg (inl' ⦋m + 1⦌ ⦋n⦌).toOrderHom h)⟩)
    · exact le_sup_of_le_right (le_iSup
        (fun j : Fin (n + 1) ↦ SSet.stdSimplex.face {(inr' ⦋m + 1⦌ ⦋n⦌).toOrderHom j}ᶜ) i)

/-- The left boundary and the right horn form the horn omitting the vertex in the right block. -/
theorem simplicialJoinStd_boundary_horn {m n : ℕ} (k : Fin (n + 2)) :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map ((SSet.boundary m).ι ×ₘ 𝟙 (Δ[n + 1] : SSet.{u})) ≫
          (simplicialJoinStdIso m (n + 1)).hom) ⊔
      SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ (SSet.horn (n + 1) k).ι) ≫
          (simplicialJoinStdIso m (n + 1)).hom) =
      SSet.horn (m + (n + 1) + 1) ((inr' ⦋m⦌ ⦋n + 1⦌).toOrderHom k) := by
  let : Nonempty ({k}ᶜ : Set (Fin (n + 2))) :=
    let ⟨i, hi⟩ := exists_ne k
    ⟨⟨i, hi⟩⟩
  rw [SSet.boundary_eq_iSup m, SSet.horn_eq_iSup (n + 1) k, leftCofaces_range, rightCofaces_range]
  apply le_antisymm
  · refine sup_le (iSup_le fun i ↦ SSet.face_le_horn _ _ ?_)
      (iSup_le fun i ↦ SSet.face_le_horn _ _ ?_)
    · intro h
      have hv := congrArg Fin.val h
      simp only [leftVertex_val, rightVertex_val] at hv
      have hi := i.isLt
      omega
    · intro h
      have hv := congrArg Fin.val h
      simp only [rightVertex_val] at hv
      exact i.property (Fin.ext (by omega))
  · rw [SSet.horn_eq_iSup]
    apply iSup_le
    rintro ⟨j, hj⟩
    rcases joinedVertex_cases (m := m) (n := n + 1) j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact le_sup_of_le_left (le_iSup
        (fun j : Fin (m + 1) ↦ SSet.stdSimplex.face {(inl' ⦋m⦌ ⦋n + 1⦌).toOrderHom j}ᶜ) i)
    · exact le_sup_of_le_right (le_iSup
        (fun j : ({k}ᶜ : Set (Fin (n + 2))) ↦
          SSet.stdSimplex.face {(inr' ⦋m⦌ ⦋n + 1⦌).toOrderHom j.val}ᶜ)
        ⟨i, fun h ↦ hj (congrArg (inr' ⦋m⦌ ⦋n + 1⦌).toOrderHom h)⟩)

end LeanFormalizations.Quasicategories
