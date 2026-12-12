module

public import LeanFormalizations.Quasicategories.AugmentedOrdinalVertices
public import LeanFormalizations.Quasicategories.OrdinalSumCuts
public import LeanFormalizations.Quasicategories.SimplicialJoin
public import Mathlib.CategoryTheory.Limits.Final

/-!
# The cut objects of the simplicial join

In the indexing category for the join of HTT Definition 1.2.8.1, a map
into an ordered sum determines a cut on its own domain. Each index
has a unique morphism to the canonical split at exactly that cut.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open scoped CategoryTheory.Prod Simplicial

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

/-- The indexing category for the pointwise join at the augmented ordinal `K`. -/
abbrev JoinIndex (K : AugmentedSimplexCategory) :=
  CostructuredArrow augmentedOrdinalSum (op K)

variable {K : AugmentedSimplexCategory}

private def indexMap (A : JoinIndex K) : K ⟶ A.left.1.unop ⊗ A.left.2.unop :=
  A.hom.unop

private def tensorCoords {D X Y : AugmentedSimplexCategory} (f : D ⟶ X ⊗ Y) :
    Fin (vertexCount D) →o Fin (vertexCount X + vertexCount Y) :=
  (Fin.castOrderIso (vertexCount_tensor X Y)).toOrderEmbedding.toOrderHom.comp
    (homOrderHomEquiv D (X ⊗ Y) f)

private theorem tensorCoords_val {D X Y : AugmentedSimplexCategory} (f : D ⟶ X ⊗ Y)
    (i : Fin (vertexCount D)) :
    (tensorCoords f i).val = (homOrderHomEquiv D (X ⊗ Y) f i).val := rfl

private theorem coords_eqToHom_val {X Y : AugmentedSimplexCategory} (h : X = Y)
    (i : Fin (vertexCount X)) :
    (homOrderHomEquiv X Y (eqToHom h) i).val = i.val := by
  cases h
  simp

private theorem cutTensorEq (c : Fin (vertexCount K + 1)) :
    ofVertexCount c.val ⊗ ofVertexCount (vertexCount K - c.val) = K := by
  have h : c.val ≤ vertexCount K := Nat.le_of_lt_succ c.isLt
  have e : vertexCount (ofVertexCount c.val ⊗ ofVertexCount (vertexCount K - c.val)) =
      vertexCount K := by
    simp [Nat.add_sub_of_le h]
  simpa only [ofVertexCount_vertexCount] using congrArg ofVertexCount e

/-- The canonical join index formed from the two segments of a cut of `K`. -/
def joinCutObject (K : AugmentedSimplexCategory) (c : Fin (vertexCount K + 1)) : JoinIndex K :=
  CostructuredArrow.mk
    (Y := (op (ofVertexCount c.val), op (ofVertexCount (vertexCount K - c.val))))
    (eqToHom (cutTensorEq c).symm).op

/-- A cut is a decomposition of the original ordinal. The indexing arrow
is the identity transported along that decomposition. -/
theorem joinCutObject_eq_mk (K : AugmentedSimplexCategory) (c : Fin (vertexCount K + 1)) :
    ∃ (A B : AugmentedSimplexCategory) (e : K = A ⊗ B),
      joinCutObject K c = CostructuredArrow.mk (Y := (op A, op B)) (eqToHom e).op :=
  ⟨ofVertexCount c.val, ofVertexCount (vertexCount K - c.val), (cutTensorEq c).symm, rfl⟩

theorem joinCutObject_left (K : AugmentedSimplexCategory) (c : Fin (vertexCount K + 1)) :
    (joinCutObject K c).left =
      (op (ofVertexCount c.val), op (ofVertexCount (vertexCount K - c.val))) := by
  unfold joinCutObject
  rfl

/-- The cut of an indexing object is the inverse image of the left block. -/
noncomputable def joinIndexCut (A : JoinIndex K) : Fin (vertexCount K + 1) :=
  OrdinalSum.cut (tensorCoords (indexMap A))

/-- Exactly the vertices before the cut map to the left block of the indexing arrow. -/
theorem joinIndexCut_spec (A : JoinIndex K) (i : Fin (vertexCount K)) :
    i.val < (joinIndexCut A).val ↔
      (homOrderHomEquiv K _ A.hom.unop i).val < vertexCount A.left.1.unop :=
  OrdinalSum.cut_spec (tensorCoords (indexMap A)) i

private theorem indexMap_w {A B : JoinIndex K} (f : A ⟶ B) :
    indexMap B ≫ (f.left.1.unop ⊗ₘ f.left.2.unop) = indexMap A :=
  congrArg Quiver.Hom.unop (CostructuredArrow.w f)

private theorem coords_comp_apply {X Y Z : AugmentedSimplexCategory}
    (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin (vertexCount X)) :
    homOrderHomEquiv X Z (f ≫ g) i = homOrderHomEquiv Y Z g (homOrderHomEquiv X Y f i) := by
  rw [homOrderHomEquiv_comp]
  rfl

private theorem tensorCoords_inl_val {X Y P Q : AugmentedSimplexCategory}
    (f : X ⟶ P) (g : Y ⟶ Q) (i : Fin (vertexCount X)) :
    (tensorCoords (f ⊗ₘ g) (homOrderHomEquiv X (X ⊗ Y) (inl X Y) i)).val =
      (homOrderHomEquiv X P f i).val := by
  rw [tensorCoords_val, ← coords_comp_apply]
  simp only [inl_comp_tensorHom, coords_comp_apply, homOrderHomEquiv_inl_val]

private theorem tensorCoords_inr_val {X Y P Q : AugmentedSimplexCategory}
    (f : X ⟶ P) (g : Y ⟶ Q) (i : Fin (vertexCount Y)) :
    (tensorCoords (f ⊗ₘ g) (homOrderHomEquiv Y (X ⊗ Y) (inr X Y) i)).val =
      vertexCount P + (homOrderHomEquiv Y Q g i).val := by
  rw [tensorCoords_val, ← coords_comp_apply]
  simp only [inr_comp_tensorHom, coords_comp_apply, homOrderHomEquiv_inr_val]

private theorem tensorVertexCases {X Y : AugmentedSimplexCategory}
    {motive : Fin (vertexCount (X ⊗ Y)) → Prop}
    (hl : ∀ i, motive (homOrderHomEquiv X (X ⊗ Y) (inl X Y) i))
    (hr : ∀ i, motive (homOrderHomEquiv Y (X ⊗ Y) (inr X Y) i))
    (i : Fin (vertexCount (X ⊗ Y))) : motive i := by
  let h := vertexCount_tensor X Y
  let j := Fin.cast h i
  change motive (Fin.cast h.symm j)
  refine Fin.addCases (motive := fun j ↦ motive (Fin.cast h.symm j)) ?_ ?_ j
  · intro k
    have e : homOrderHomEquiv X (X ⊗ Y) (inl X Y) k =
        Fin.cast h.symm (Fin.castAdd (vertexCount Y) k) :=
      Fin.ext (homOrderHomEquiv_inl_val X Y k)
    rw [← e]
    exact hl k
  · intro k
    have e : homOrderHomEquiv Y (X ⊗ Y) (inr X Y) k =
        Fin.cast h.symm (Fin.natAdd (vertexCount X) k) :=
      Fin.ext (homOrderHomEquiv_inr_val X Y k)
    rw [← e]
    exact hr k

private theorem tensorCoords_lt_iff {X Y P Q : AugmentedSimplexCategory}
    (f : X ⟶ P) (g : Y ⟶ Q) (i : Fin (vertexCount (X ⊗ Y))) :
    (tensorCoords (f ⊗ₘ g) i).val < vertexCount P ↔ i.val < vertexCount X := by
  refine tensorVertexCases
    (motive := fun j ↦ (tensorCoords (f ⊗ₘ g) j).val < vertexCount P ↔ j.val < vertexCount X)
    ?_ ?_ i
  · intro k
    rw [tensorCoords_inl_val, homOrderHomEquiv_inl_val]
    exact iff_of_true (homOrderHomEquiv X P f k).isLt k.isLt
  · intro k
    rw [tensorCoords_inr_val, homOrderHomEquiv_inr_val]
    omega

/-- A vertex in the left block of the target of a tensor map is hit exactly
when its unshifted vertex is hit by the left factor map. -/
theorem tensor_mem_range_inl {X Y P Q : AugmentedSimplexCategory}
    (f : X ⟶ P) (g : Y ⟶ Q) (i : Fin (vertexCount P)) :
    homOrderHomEquiv P (P ⊗ Q) (inl P Q) i ∈
        Set.range (homOrderHomEquiv (X ⊗ Y) (P ⊗ Q) (f ⊗ₘ g)) ↔
      i ∈ Set.range (homOrderHomEquiv X P f) := by
  constructor
  · rintro ⟨j, hj⟩
    refine tensorVertexCases
      (motive := fun k ↦ homOrderHomEquiv (X ⊗ Y) (P ⊗ Q) (f ⊗ₘ g) k =
        homOrderHomEquiv P (P ⊗ Q) (inl P Q) i → i ∈ Set.range (homOrderHomEquiv X P f))
      ?_ ?_ j hj
    · intro k h
      have hv := congrArg Fin.val h
      rw [← tensorCoords_val (f ⊗ₘ g), tensorCoords_inl_val, homOrderHomEquiv_inl_val] at hv
      exact ⟨k, Fin.ext hv⟩
    · intro k h
      have hv := congrArg Fin.val h
      rw [← tensorCoords_val (f ⊗ₘ g), tensorCoords_inr_val, homOrderHomEquiv_inl_val] at hv
      have hi := i.isLt
      omega
  · rintro ⟨k, rfl⟩
    refine ⟨homOrderHomEquiv X (X ⊗ Y) (inl X Y) k, Fin.ext ?_⟩
    rw [← tensorCoords_val (f ⊗ₘ g), tensorCoords_inl_val, homOrderHomEquiv_inl_val]

/-- A vertex in the right block of the target of a tensor map is hit exactly
when its vertex within that block is hit by the right factor map. -/
theorem tensor_mem_range_inr {X Y P Q : AugmentedSimplexCategory}
    (f : X ⟶ P) (g : Y ⟶ Q) (i : Fin (vertexCount Q)) :
    homOrderHomEquiv Q (P ⊗ Q) (inr P Q) i ∈
        Set.range (homOrderHomEquiv (X ⊗ Y) (P ⊗ Q) (f ⊗ₘ g)) ↔
      i ∈ Set.range (homOrderHomEquiv Y Q g) := by
  constructor
  · rintro ⟨j, hj⟩
    refine tensorVertexCases
      (motive := fun k ↦ homOrderHomEquiv (X ⊗ Y) (P ⊗ Q) (f ⊗ₘ g) k =
        homOrderHomEquiv Q (P ⊗ Q) (inr P Q) i → i ∈ Set.range (homOrderHomEquiv Y Q g))
      ?_ ?_ j hj
    · intro k h
      have hv := congrArg Fin.val h
      rw [← tensorCoords_val (f ⊗ₘ g), tensorCoords_inl_val, homOrderHomEquiv_inr_val] at hv
      have hk := (homOrderHomEquiv X P f k).isLt
      omega
    · intro k h
      have hv := congrArg Fin.val h
      rw [← tensorCoords_val (f ⊗ₘ g), tensorCoords_inr_val, homOrderHomEquiv_inr_val] at hv
      exact ⟨k, Fin.ext (Nat.add_left_cancel hv)⟩
  · rintro ⟨k, rfl⟩
    refine ⟨homOrderHomEquiv Y (X ⊗ Y) (inr X Y) k, Fin.ext ?_⟩
    rw [← tensorCoords_val (f ⊗ₘ g), tensorCoords_inr_val, homOrderHomEquiv_inr_val]

/-- The index map in a canonical cut parametrizes all vertices of its two segments.
Precomposition by it therefore preserves the vertex image. -/
theorem joinCutObject_range_comp (K : AugmentedSimplexCategory) (c : Fin (vertexCount K + 1))
    {D : AugmentedSimplexCategory}
    (f : (joinCutObject K c).left.1.unop ⊗ (joinCutObject K c).left.2.unop ⟶ D) :
    Set.range (homOrderHomEquiv K D ((joinCutObject K c).hom.unop ≫ f)) =
      Set.range (homOrderHomEquiv _ D f) := by
  let h := cutTensorEq c
  let s : K ⟶ (joinCutObject K c).left.1.unop ⊗ (joinCutObject K c).left.2.unop :=
    (joinCutObject K c).hom.unop
  change Set.range (homOrderHomEquiv K D (s ≫ f)) = Set.range (homOrderHomEquiv _ D f)
  have hs : Function.Surjective (homOrderHomEquiv K _ s) := by
    change Function.Surjective (homOrderHomEquiv K _ (eqToHom h.symm))
    intro j
    refine ⟨Fin.cast (congrArg vertexCount h) j, Fin.ext ?_⟩
    rw [coords_eqToHom_val]
    rfl
  ext y
  constructor
  · rintro ⟨i, hi⟩
    rw [coords_comp_apply] at hi
    exact ⟨_, hi⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := hs j
    exact ⟨i, by rw [coords_comp_apply, hi, hj]⟩

private theorem joinCutObject_cut (c : Fin (vertexCount K + 1)) :
    joinIndexCut (joinCutObject K c) = c := by
  symm
  apply OrdinalSum.cut_unique
  intro i
  rw [tensorCoords_val]
  change i.val < c.val ↔
    (homOrderHomEquiv _ _ (eqToHom (cutTensorEq c).symm) i).val <
      vertexCount (ofVertexCount c.val)
  rw [coords_eqToHom_val, vertexCount_ofVertexCount]

/-- Morphisms in the join indexing category preserve the cut. -/
theorem joinIndexCut_eq_of_hom {A B : JoinIndex K} (f : A ⟶ B) :
    joinIndexCut A = joinIndexCut B := by
  symm
  apply OrdinalSum.cut_unique
  intro i
  rw [show i.val < (joinIndexCut B).val ↔ _ from OrdinalSum.cut_spec (tensorCoords (indexMap B)) i]
  rw [tensorCoords_val (indexMap B), tensorCoords_val (indexMap A), ← indexMap_w f,
    coords_comp_apply]
  exact (tensorCoords_lt_iff f.left.1.unop f.left.2.unop
    (homOrderHomEquiv _ _ (indexMap B) i)).symm

private theorem cutLeft_val {r a b : ℕ} (f : Fin r →o Fin (a + b))
    (i : Fin (OrdinalSum.cut f).val) :
    (OrdinalSum.leftMap f i).val =
      (f (Fin.cast (Nat.add_sub_of_le (OrdinalSum.cut_le f))
        (Fin.castAdd (r - (OrdinalSum.cut f).val) i))).val := by
  have h := OrdinalSum.recombine f (Fin.cast (Nat.add_sub_of_le (OrdinalSum.cut_le f))
    (Fin.castAdd (r - (OrdinalSum.cut f).val) i))
  rw [Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left] at h
  exact congrArg Fin.val h

private theorem cutRight_val {r a b : ℕ} (f : Fin r →o Fin (a + b))
    (i : Fin (r - (OrdinalSum.cut f).val)) :
    a + (OrdinalSum.rightMap f i).val =
      (f (Fin.cast (Nat.add_sub_of_le (OrdinalSum.cut_le f))
        (Fin.natAdd (OrdinalSum.cut f).val i))).val := by
  have h := OrdinalSum.recombine f (Fin.cast (Nat.add_sub_of_le (OrdinalSum.cut_le f))
    (Fin.natAdd (OrdinalSum.cut f).val i))
  rw [Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right] at h
  exact congrArg Fin.val h

private noncomputable def cutLeft (A : JoinIndex K) :
    ofVertexCount (joinIndexCut A).val ⟶ A.left.1.unop :=
  (homOrderHomEquiv _ _).symm ((OrdinalSum.leftMap (tensorCoords (indexMap A))).comp
    (Fin.castOrderIso (vertexCount_ofVertexCount _)).toOrderEmbedding.toOrderHom)

private noncomputable def cutRight (A : JoinIndex K) :
    ofVertexCount (vertexCount K - (joinIndexCut A).val) ⟶ A.left.2.unop :=
  (homOrderHomEquiv _ _).symm ((OrdinalSum.rightMap (tensorCoords (indexMap A))).comp
    (Fin.castOrderIso (vertexCount_ofVertexCount _)).toOrderEmbedding.toOrderHom)

private theorem cutTensor_hom (A : JoinIndex K) :
    cutLeft A ⊗ₘ cutRight A = eqToHom (cutTensorEq (joinIndexCut A)) ≫ indexMap A := by
  let c := joinIndexCut A
  let L := ofVertexCount c.val
  let R := ofVertexCount (vertexCount K - c.val)
  let h := cutTensorEq c
  let f := tensorCoords (indexMap A)
  apply (homOrderHomEquiv _ _).injective
  apply OrderHom.ext
  funext j
  apply Fin.ext
  change ((homOrderHomEquiv (L ⊗ R) _ (cutLeft A ⊗ₘ cutRight A)) j).val =
    ((homOrderHomEquiv (L ⊗ R) _ (eqToHom h ≫ indexMap A)) j).val
  rw [← tensorCoords_val, coords_comp_apply, ← tensorCoords_val]
  refine tensorVertexCases
    (motive := fun j ↦ (tensorCoords (cutLeft A ⊗ₘ cutRight A) j).val =
      (f (homOrderHomEquiv (L ⊗ R) K (eqToHom h) j)).val) ?_ ?_ j
  · intro i
    rw [tensorCoords_inl_val]
    let i' := Fin.cast (vertexCount_ofVertexCount c.val) i
    have e : homOrderHomEquiv _ _ (eqToHom h) (homOrderHomEquiv L _ (inl L R) i) =
        Fin.cast (Nat.add_sub_of_le (OrdinalSum.cut_le f))
          (Fin.castAdd (vertexCount K - c.val) i') := by
      apply Fin.ext
      rw [coords_eqToHom_val, homOrderHomEquiv_inl_val]
      rfl
    rw [e]
    rw [cutLeft, Equiv.apply_symm_apply]
    change (OrdinalSum.leftMap f i').val = _
    exact cutLeft_val f i'
  · intro i
    rw [tensorCoords_inr_val]
    let i' := Fin.cast (vertexCount_ofVertexCount (vertexCount K - c.val)) i
    have e : homOrderHomEquiv _ _ (eqToHom h) (homOrderHomEquiv R _ (inr L R) i) =
        Fin.cast (Nat.add_sub_of_le (OrdinalSum.cut_le f)) (Fin.natAdd c.val i') := by
      apply Fin.ext
      rw [coords_eqToHom_val, homOrderHomEquiv_inr_val]
      change vertexCount L + i.val = c.val + i.val
      rw [vertexCount_ofVertexCount]
    rw [e]
    rw [cutRight, Equiv.apply_symm_apply]
    change _ + (OrdinalSum.rightMap f i').val = _
    exact cutRight_val f i'

/-- The two restrictions give a morphism to the canonical object at this cut. -/
noncomputable def joinIndexToCut (A : JoinIndex K) : A ⟶ joinCutObject K (joinIndexCut A) :=
  CostructuredArrow.homMk ((cutLeft A).op ×ₘ (cutRight A).op) (by
    apply Quiver.Hom.unop_inj
    change eqToHom (cutTensorEq (joinIndexCut A)).symm ≫
      (cutLeft A ⊗ₘ cutRight A) = indexMap A
    rw [cutTensor_hom, ← Category.assoc, eqToHom_trans]
    simp)

private theorem tensorHom_components {X Y P Q : AugmentedSimplexCategory}
    {f f' : X ⟶ P} {g g' : Y ⟶ Q} (h : f ⊗ₘ g = f' ⊗ₘ g') : f = f' ∧ g = g' := by
  constructor
  · apply (homOrderHomEquiv X P).injective
    apply OrderHom.ext
    funext i
    apply Fin.ext
    have e := congrArg (fun m ↦ (tensorCoords m (homOrderHomEquiv X _ (inl X Y) i)).val) h
    simpa only [tensorCoords_inl_val] using e
  · apply (homOrderHomEquiv Y Q).injective
    apply OrderHom.ext
    funext i
    apply Fin.ext
    have e := congrArg (fun m ↦ (tensorCoords m (homOrderHomEquiv Y _ (inr X Y) i)).val) h
    exact Nat.add_left_cancel (by simpa only [tensorCoords_inr_val] using e)

/-- A morphism to a chosen cut object is possible only at the cut of the source. -/
theorem joinIndexToCut_index {A : JoinIndex K} {c : Fin (vertexCount K + 1)}
    (f : A ⟶ joinCutObject K c) : c = joinIndexCut A := by
  rw [joinIndexCut_eq_of_hom f, joinCutObject_cut]

/-- For any fixed cut there is at most one morphism from the index to its cut object. -/
theorem joinIndexToCut_eq {A : JoinIndex K} {c : Fin (vertexCount K + 1)}
    (f g : A ⟶ joinCutObject K c) : f = g := by
  apply CostructuredArrow.hom_ext
  have : IsIso (indexMap (joinCutObject K c)) := by
    change IsIso (eqToHom (cutTensorEq c).symm)
    infer_instance
  have e := (cancel_epi (indexMap (joinCutObject K c))).1 ((indexMap_w f).trans (indexMap_w g).symm)
  obtain ⟨hl, hr⟩ := tensorHom_components e
  exact Prod.ext (Quiver.Hom.unop_inj hl) (Quiver.Hom.unop_inj hr)

/-- The discrete family of canonical cut objects. -/
@[expose] def joinCutFunctor (K : AugmentedSimplexCategory) :
    Discrete (Fin (vertexCount K + 1)) ⥤ JoinIndex K :=
  Discrete.functor (joinCutObject K)

/-- The cut objects form a final family in the actual pointwise join indexing category. -/
theorem joinCutFunctor_final (K : AugmentedSimplexCategory) : (joinCutFunctor K).Final where
  out A := by
    have : Nonempty (StructuredArrow A (joinCutFunctor K)) :=
      ⟨StructuredArrow.mk (Y := Discrete.mk (joinIndexCut A)) (joinIndexToCut A)⟩
    have : Subsingleton (StructuredArrow A (joinCutFunctor K)) := ⟨fun x y ↦ by
      obtain ⟨⟨i⟩, fi, rfl⟩ := x.mk_surjective
      obtain ⟨⟨j⟩, fj, rfl⟩ := y.mk_surjective
      have e := (joinIndexToCut_index fi).trans (joinIndexToCut_index fj).symm
      change i = j at e
      subst j
      rw [joinIndexToCut_eq fi fj]⟩
    infer_instance

-- [2] → [1] ⊗ [0] repeats the last vertex and crosses the cut at 1.
private def exampleIndex : JoinIndex (.of ⦋2⦌) :=
  CostructuredArrow.mk (Y := (op (.of ⦋1⦌), op (.of ⦋0⦌)))
    (AugmentedSimplexCategory.inclusion.map (SimplexCategory.mkHom
      ⟨fun i ↦ ⟨min (2 * i.val) 2, Nat.lt_succ_of_le (min_le_right _ _)⟩,
        fun _ _ h ↦ min_le_min_right _ (Nat.mul_le_mul_left 2 h)⟩)).op

example : joinIndexCut exampleIndex = (1 : Fin 4) := by
  symm
  apply OrdinalSum.cut_unique
  intro i
  change i.val < 1 ↔ min (2 * i.val) 2 < 2
  omega

-- The first segment can be empty.
example (K : AugmentedSimplexCategory) :
    joinIndexCut (joinCutObject K ⟨0, Nat.zero_lt_succ _⟩) =
      ⟨0, Nat.zero_lt_succ _⟩ :=
  joinCutObject_cut _

private def imageExampleLeft : (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ⟶ .of ⦋1⦌ :=
  inclusion.map (SimplexCategory.δ (0 : Fin 2))

private def imageExampleRight : (WithInitial.of ⦋1⦌ : AugmentedSimplexCategory) ⟶ .of ⦋1⦌ :=
  inclusion.map (⦋1⦌.const ⦋1⦌ 0)

-- The left vertex 0 stays absent despite the nonidentity right map.
example :
    homOrderHomEquiv _ _ (inl (.of ⦋1⦌) (.of ⦋1⦌)) ⟨0, by decide⟩ ∉
      Set.range (homOrderHomEquiv _ _ (imageExampleLeft ⊗ₘ imageExampleRight)) := by
  rw [tensor_mem_range_inl]
  rintro ⟨j, hj⟩
  have he : j = ⟨0, by decide⟩ := @Subsingleton.elim (Fin 1) inferInstance _ _
  rw [he] at hj
  exact (by decide : (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 ≠ 0) hj

-- The right vertex 0 is hit, even though the left map hits just vertex 1.
example :
    homOrderHomEquiv _ _ (inr (.of ⦋1⦌) (.of ⦋1⦌)) ⟨0, by decide⟩ ∈
      Set.range (homOrderHomEquiv _ _ (imageExampleLeft ⊗ₘ imageExampleRight)) := by
  rw [tensor_mem_range_inr]
  exact ⟨⟨0, by decide⟩, rfl⟩

example {X P Q : AugmentedSimplexCategory} (f : X ⟶ P) (g : WithInitial.star ⟶ Q)
    (i : Fin (vertexCount Q)) :
    homOrderHomEquiv Q _ (inr P Q) i ∉ Set.range (homOrderHomEquiv _ _ (f ⊗ₘ g)) := by
  rw [tensor_mem_range_inr]
  rintro ⟨j, _⟩
  exact Fin.elim0 j

end LeanFormalizations.Quasicategories
