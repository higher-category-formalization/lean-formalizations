module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Generating inner anodynes with the two-dimensional inner horn

Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 3.2.3.
The explicit maps between an ordinal and its product with the ordinal
`[2]` give a retract of arrows involving the actual horn union.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- The two-dimensional inner horn used in the pushout products. -/
abbrev triangleHorn : (Δ[2] : SSet.{u}).Subcomplex := Λ[2, 1]

private def sectionCoordinate {n : ℕ} (k : Fin (n + 1)) : Fin (n + 1) →o Fin 3 where
  toFun j := if j < k then 0 else if j = k then 1 else 2
  monotone' := by
    intro a b hab
    dsimp
    split_ifs <;> omega

private def clamp {n : ℕ} (k : Fin (n + 1)) : Fin 3 × Fin (n + 1) →o Fin (n + 1) where
  toFun p := if p.1 = 0 then min p.2 k else if p.1 = 1 then k else max p.2 k
  monotone' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hij : i ≤ j := h.1
    have hab : a ≤ b := h.2
    dsimp
    split_ifs
    · exact min_le_min_right _ hab
    · exact min_le_right _ _
    · exact (min_le_right _ _).trans (le_max_right _ _)
    · omega
    · rfl
    · exact le_max_right _ _
    · omega
    · omega
    · exact max_le_max_right _ hab

private theorem clamp_section {n : ℕ} (k j : Fin (n + 1)) :
    clamp k (sectionCoordinate k j, j) = j := by
  change (if (if j < k then (0 : Fin 3) else if j = k then 1 else 2) = 0 then min j k
    else if (if j < k then (0 : Fin 3) else if j = k then 1 else 2) = 1 then k else max j k) = j
  by_cases h : j < k
  · simp [h, min_eq_left (le_of_lt h)]
  · by_cases hj : j = k
    · subst j
      simp
    · simp [h, hj, max_eq_left (le_of_not_gt h)]

/-- The ordinal section of Cisinski 3.2.3, on the actual standard simplices. -/
def triangleHornSection {n : ℕ} (k : Fin (n + 1)) :
    (Δ[n] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[n] where
  app _ := ↾fun x => (stdSimplex.objMk ((sectionCoordinate k).comp (stdSimplex.asOrderHom x)), x)
  naturality _ _ _ := rfl

/-- The ordinal retraction of Cisinski 3.2.3, on the actual standard simplices. -/
def triangleHornRetraction {n : ℕ} (k : Fin (n + 1)) :
    (Δ[2] : SSet.{u}) ⊗ Δ[n] ⟶ Δ[n] where
  app _ := ↾fun x => stdSimplex.objMk
    ((clamp k).comp (OrderHom.prod (stdSimplex.asOrderHom x.1) (stdSimplex.asOrderHom x.2)))
  naturality _ _ _ := rfl

/-- The section chooses a row of the triangle according to the input vertex. -/
theorem triangleHornSection_app_fst {n d : ℕ} (k : Fin (n + 1)) (x : (Δ[n] : SSet.{u}) _⦋d⦌)
    (j : Fin (d + 1)) :
    ((triangleHornSection k).app (op ⦋d⦌) x).1 j =
      if x j < k then 0 else if x j = k then 1 else 2 := by
  unfold triangleHornSection sectionCoordinate
  rfl

/-- The section preserves the simplex in the second factor. -/
@[simp]
theorem triangleHornSection_app_snd {n d : ℕ} (k : Fin (n + 1)) (x : (Δ[n] : SSet.{u}) _⦋d⦌) :
    ((triangleHornSection k).app (op ⦋d⦌) x).2 = x := by
  unfold triangleHornSection
  rfl

/-- On each vertex of a product simplex, the retraction clamps the column
towards the chosen middle vertex according to the triangle row. -/
theorem triangleHornRetraction_app_apply {n d : ℕ} (k : Fin (n + 1))
    (x : (Δ[2] ⊗ Δ[n] : SSet.{u}) _⦋d⦌) (j : Fin (d + 1)) :
    ((triangleHornRetraction k).app (op ⦋d⦌) x) j =
      if x.1 j = 0 then min (x.2 j) k else if x.1 j = 1 then k else max (x.2 j) k := by
  unfold triangleHornRetraction clamp
  rfl

@[simp]
theorem triangleHornSection_retraction {n : ℕ} (k : Fin (n + 1)) :
    triangleHornSection.{u} k ≫ triangleHornRetraction k = 𝟙 Δ[n] := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro j
  exact clamp_section k (x j)

private theorem clamp_column_of_ne {n : ℕ} {k l j : Fin (n + 1)} {i : Fin 3}
    (hl : l ≠ k) (h : clamp k (i, j) = l) : j = l := by
  change (if i = 0 then min j k else if i = 1 then k else max j k) = l at h
  split at h
  · rcases min_choice j k with hmin | hmin
    · exact hmin.symm.trans h
    · exact (hl (hmin.symm.trans h).symm).elim
  · split at h
    · exact (hl h.symm).elim
    · rcases max_choice j k with hmax | hmax
      · exact hmax.symm.trans h
      · exact (hl (hmax.symm.trans h).symm).elim

private theorem le_clamp_of_ne_zero {n : ℕ} {k j : Fin (n + 1)} {i : Fin 3} (hi : i ≠ 0) :
    k ≤ clamp k (i, j) := by
  change k ≤ (if i = 0 then min j k else if i = 1 then k else max j k)
  rw [ite_eq_right hi]
  split
  · exact le_rfl
  · exact le_max_right _ _

private theorem clamp_le_of_ne_two {n : ℕ} {k j : Fin (n + 1)} {i : Fin 3} (hi : i ≠ 2) :
    clamp k (i, j) ≤ k := by
  change (if i = 0 then min j k else if i = 1 then k else max j k) ≤ k
  split
  · exact min_le_right _ _
  · split
    · exact le_rfl
    · have : i = 2 := by omega
      exact (hi this).elim

private theorem range_triangleHornSection {n : ℕ} (k : Fin (n + 1)) :
    Subcomplex.range ((horn.{u} n k).ι ≫ triangleHornSection k) ≤
      triangleHorn.unionProd (horn n k) := by
  rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
  exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl x.property)

private theorem range_triangleHornRetraction {n : ℕ} (k : Fin (n + 1))
    (h₀ : 0 < k) (hn : k < Fin.last n) :
    Subcomplex.range ((triangleHorn.unionProd (horn.{u} n k)).ι ≫ triangleHornRetraction k) ≤
      horn n k := by
  rintro ⟨⟨m⟩⟩ _ ⟨z, rfl⟩
  change (triangleHornRetraction k).app (op ⦋m⦌) z.val ∈ (horn n k).obj (op ⦋m⦌)
  apply (mem_horn_iff_notMem_range _ k).2
  rcases (Subcomplex.mem_unionProd_iff _ _ z.val).1 z.property with hy | hx
  · obtain ⟨l, hl, hmiss⟩ := (mem_horn_iff_notMem_range _ k).1 hy
    refine ⟨l, hl, ?_⟩
    rintro ⟨j, hj⟩
    exact hmiss ⟨j, clamp_column_of_ne hl hj⟩
  · obtain ⟨i, hi, hmiss⟩ := (mem_horn_iff_notMem_range _ (1 : Fin 3)).1 hx
    have hi' : i = 0 ∨ i = 2 := by fin_cases i <;> simp_all
    rcases hi' with rfl | rfl
    · refine ⟨0, h₀.ne, ?_⟩
      rintro ⟨j, hj⟩
      have h := le_clamp_of_ne_zero (k := k) (j := z.val.2 j)
        (i := z.val.1 j) (fun hj' => hmiss ⟨j, hj'⟩)
      change clamp k (z.val.1 j, z.val.2 j) = 0 at hj
      exact (not_le_of_gt h₀) (hj ▸ h)
    · refine ⟨Fin.last n, hn.ne.symm, ?_⟩
      rintro ⟨j, hj⟩
      have h := clamp_le_of_ne_two (k := k) (j := z.val.2 j)
        (i := z.val.1 j) (fun hj' => hmiss ⟨j, hj'⟩)
      change clamp k (z.val.1 j, z.val.2 j) = Fin.last n at hj
      exact (not_le_of_gt hn) (hj ▸ h)

/-- Every inner horn inclusion is a retract of its pushout product with the
two-dimensional inner horn. -/
noncomputable def innerHornRetractTriangleHornProduct {n : ℕ} (k : Fin (n + 1))
    (h₀ : 0 < k) (hn : k < Fin.last n) :
    RetractArrow (horn.{u} n k).ι (triangleHorn.unionProd (horn n k)).ι := by
  let A := horn.{u} n k
  let B := triangleHorn.unionProd A
  let s := triangleHornSection.{u} k
  let r := triangleHornRetraction.{u} k
  let i := Subcomplex.lift (A.ι ≫ s) (range_triangleHornSection k)
  let p := Subcomplex.lift (B.ι ≫ r) (range_triangleHornRetraction k h₀ hn)
  have hi : i ≫ B.ι = A.ι ≫ s := Subcomplex.lift_ι _ _
  have hp : p ≫ A.ι = B.ι ≫ r := Subcomplex.lift_ι _ _
  refine ⟨Arrow.homMk i s hi, Arrow.homMk p r hp, ?_⟩
  apply Arrow.hom_ext
  · change i ≫ p = 𝟙 A.toSSet
    apply (cancel_mono A.ι).1
    rw [Category.assoc, hp, ← Category.assoc, hi, Category.assoc]
    simp [s, r]
  · exact triangleHornSection_retraction k

/-- The forward square of the arrow retract uses the actual ordinal section. -/
@[simp]
theorem innerHornRetractTriangleHornProduct_i_right {n : ℕ} (k : Fin (n + 1))
    (h₀ : 0 < k) (hn : k < Fin.last n) :
    (innerHornRetractTriangleHornProduct.{u} k h₀ hn).i.right = triangleHornSection k := by
  unfold innerHornRetractTriangleHornProduct
  rfl

/-- The backward square of the arrow retract uses the actual ordinal retraction. -/
@[simp]
theorem innerHornRetractTriangleHornProduct_r_right {n : ℕ} (k : Fin (n + 1))
    (h₀ : 0 < k) (hn : k < Fin.last n) :
    (innerHornRetractTriangleHornProduct.{u} k h₀ hn).r.right = triangleHornRetraction k := by
  unfold innerHornRetractTriangleHornProduct
  rfl

/-- The pushout products of the two-dimensional inner horn with all
boundary inclusions. -/
def triangleHornBoundaryProducts : MorphismProperty SSet.{u} :=
  ofHoms fun n : ℕ => (triangleHorn.unionProd ∂Δ[n]).ι

/-- Identify a boundary-product generator by its actual arrow. -/
theorem triangleHornBoundaryProducts_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    triangleHornBoundaryProducts f ↔
      ∃ n : ℕ, Arrow.mk f = Arrow.mk (triangleHorn.unionProd ∂Δ[n]).ι := by
  rw [triangleHornBoundaryProducts, ofHoms_iff]

/-- The literal triangle-horn product with a boundary is a generator. -/
theorem mem_triangleHornBoundaryProducts (n : ℕ) :
    triangleHornBoundaryProducts (triangleHorn.unionProd.{u} ∂Δ[n]).ι :=
  (triangleHornBoundaryProducts_iff _).2 ⟨n, rfl⟩

private abbrev TriangleHornMonoBox :=
  Σ i : {i : Arrow SSet.{u} // Mono i.hom},
    (curriedTensor SSet.{u}).PushoutObjObj triangleHorn.ι i.val.hom

/-- The pushout products of the two-dimensional inner horn with all
monomorphisms, allowing any representative of the pushout. -/
def triangleHornMonoProducts : MorphismProperty SSet.{u} :=
  ofHoms fun d : TriangleHornMonoBox.{u} => d.2.ι

/-- Identify a monomorphism-product generator by the original monomorphism
and its chosen pushout product. -/
theorem triangleHornMonoProducts_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    triangleHornMonoProducts f ↔
      ∃ (i : Arrow SSet.{u}) (_ : Mono i.hom)
        (square : (curriedTensor SSet.{u}).PushoutObjObj triangleHorn.ι i.hom),
        Arrow.mk f = Arrow.mk square.ι := by
  rw [triangleHornMonoProducts, ofHoms_iff]
  constructor
  · rintro ⟨⟨⟨i, hi⟩, square⟩, h⟩
    exact ⟨i, hi, square, h⟩
  · rintro ⟨i, hi, square, h⟩
    exact ⟨⟨⟨i, hi⟩, square⟩, h⟩

/-- Any chosen pushout product with a monomorphism is a generator. -/
theorem mem_triangleHornMonoProducts {A B : SSet.{u}} {i : A ⟶ B} [Mono i]
    (square : (curriedTensor SSet.{u}).PushoutObjObj triangleHorn.ι i) :
    triangleHornMonoProducts square.ι :=
  (triangleHornMonoProducts_iff _).2 ⟨Arrow.mk i, ‹Mono i›, square, rfl⟩

private theorem boundaryProducts_le_monoProducts :
    triangleHornBoundaryProducts.{u} ≤ triangleHornMonoProducts := by
  rw [triangleHornBoundaryProducts, ofHoms_le_iff]
  intro n
  exact mem_triangleHornMonoProducts (Subcomplex.unionProd.pushoutObjObj triangleHorn ∂Δ[n])

private theorem monoProducts_le_innerAnodyne :
    triangleHornMonoProducts.{u} ≤ innerAnodyneExtensions := by
  rw [triangleHornMonoProducts, ofHoms_le_iff]
  rintro ⟨⟨i, hi⟩, square⟩
  let : Mono i.hom := hi
  exact innerAnodyneExtensions_pushoutObjObjι' square
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))

/-- For these product generators, right lifting against the boundary
products implies right lifting against every monomorphism product. -/
theorem rlp_triangleHornBoundaryProducts_eq :
    triangleHornBoundaryProducts.{u}.rlp = triangleHornMonoProducts.rlp := by
  apply le_antisymm ?_ (antitone_rlp boundaryProducts_le_monoProducts)
  intro X Y p hp
  rintro _ _ _ ⟨⟨⟨i, hi⟩, square⟩⟩
  let box := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom triangleHorn.ι p
  rw [MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff square box]
  suffices h : (monomorphisms SSet.{u}).rlp box.π from h i.hom hi
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  rw [← MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff
    (Subcomplex.unionProd.pushoutObjObj triangleHorn ∂Δ[n]) box,
    Subcomplex.unionProd.pushoutObjObj_ι]
  exact hp _ (mem_triangleHornBoundaryProducts n)

/-- The two-dimensional horn tested against all monomorphisms detects
exactly the inner fibrations. -/
theorem rlp_triangleHornMonoProducts_eq :
    triangleHornMonoProducts.{u}.rlp = innerFibrations := by
  apply le_antisymm ?_ (by
    change innerHornInclusions.rlp ≤ _
    rw [← rlp_llp_rlp innerHornInclusions, ← innerAnodyneExtensions_eq_llp_rlp]
    exact antitone_rlp monoProducts_le_innerAnodyne)
  intro X Y p hp
  rintro _ _ _ ⟨k, h₀, hn⟩
  let j := (triangleHorn.unionProd (horn _ k)).ι
  have hj : triangleHornMonoProducts j :=
    mem_triangleHornMonoProducts (Subcomplex.unionProd.pushoutObjObj triangleHorn (horn _ k))
  let : HasLiftingProperty j p := hp j hj
  exact (innerHornRetractTriangleHornProduct k h₀ hn).leftLiftingProperty p

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

private instance : MorphismProperty.IsSmall.{u} triangleHornBoundaryProducts.{u} := by
  unfold triangleHornBoundaryProducts
  exact isSmall_ofHoms _

private instance : IsCardinalForSmallObjectArgument triangleHornBoundaryProducts.{u}
    Cardinal.aleph0.{u} where
  preservesColimit {A B X Y} i hi f hf := by
    obtain ⟨n⟩ := hi
    let : (triangleHorn.unionProd ∂Δ[n]).toSSet.Finite :=
      SSet.finite_of_mono (triangleHorn.unionProd ∂Δ[n]).ι
    infer_instance

private instance : HasSmallObjectArgument.{u} triangleHornBoundaryProducts.{u} where
  exists_cardinal := ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-- Cisinski 3.2.3 (a) = (b), expressed as the actual saturated closure
under coproducts, pushouts, transfinite compositions and retracts. -/
theorem innerAnodyneExtensions_eq_triangleHornBoundarySaturation :
    innerAnodyneExtensions.{u} =
      (transfiniteCompositions.{u} (coproducts.{u} triangleHornBoundaryProducts.{u}).pushouts).retracts := by
  rw [← llp_rlp_of_hasSmallObjectArgument, rlp_triangleHornBoundaryProducts_eq,
    rlp_triangleHornMonoProducts_eq]
  rfl

/-- Cisinski 3.2.3 (a) = (c), with the same saturated closure and
all monomorphisms in place of boundary inclusions. -/
theorem innerAnodyneExtensions_eq_triangleHornMonoSaturation :
    innerAnodyneExtensions.{u} =
      (transfiniteCompositions.{u} (coproducts.{u} triangleHornMonoProducts.{u}).pushouts).retracts := by
  apply le_antisymm
  · rw [innerAnodyneExtensions_eq_triangleHornBoundarySaturation]
    exact retracts_monotone (transfiniteCompositions_monotone
      (pushouts_monotone (coproducts_monotone boundaryProducts_le_monoProducts)))
  · rw [retracts_le_iff, transfiniteCompositions_le_iff, pushouts_le_iff, coproducts_le_iff]
    exact monoProducts_le_innerAnodyne

end LeanFormalizations.Quasicategories
