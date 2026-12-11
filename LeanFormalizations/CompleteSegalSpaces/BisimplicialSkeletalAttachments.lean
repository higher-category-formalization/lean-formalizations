module

public import LeanFormalizations.CompleteSegalSpaces.BisimplicialCellDegrees
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.CategoryTheory.Subfunctor.Image

import Mathlib.CategoryTheory.Limits.Types.Pushouts

import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting

/-!
# Relative skeletal attachment for bisimplicial sets

The relative skeletal stage at bound k contains the original
subpresheaf and the bisimplices of total degree less than k.
These stages increase from the original subpresheaf. The difference between successive stages
consists exactly of two degeneracies of missing generators of
degree k. These are the interiors of the characteristic cells,
whose boundaries are already in the previous stage. For a
monomorphism of bisimplicial sets, take the range of its uncurried
map as the starting subpresheaf.
-/

@[expose] public section

open CategoryTheory Functor Limits Opposite
open scoped Simplicial

universe u
namespace LeanFormalizations.CompleteSegalSpaces

set_option backward.isDefEq.respectTransparency false in
/-- The subpresheaf of bisimplices of total degree strictly below the bound. -/
noncomputable def bisimplicialSkeletalStage (X : BisimplicialSet.{u}) (k : ℕ) :
    Subfunctor (Functor.uncurry.obj X) where
  obj j := {x | biSimplexDegree (m := j.1.unop.len) (n := j.2.unop.len) x < k}
  map {U V} i := by
    intro x hx
    have h := (ConcreteCategory.congr_hom ((X.map i.1).naturality i.2) x).symm
    change biSimplexDegree (m := V.1.unop.len) (n := V.2.unop.len)
      ((X.obj V.1).map i.2 ((X.map i.1).app U.2 x)) < k
    change (X.obj V.1).map i.2 ((X.map i.1).app U.2 x) = biSimplexRestrict i.1.unop i.2.unop x at h
    rw [h]
    exact (biSimplexDegree_restrict_le i.1.unop i.2.unop x).trans_lt hx

/-- The absolute stages increase with the total degree bound. -/
theorem bisimplicialSkeletalStage_mono (X : BisimplicialSet.{u}) :
    Monotone (bisimplicialSkeletalStage X) :=
  fun _ _ h _ _ hx ↦ hx.trans_le h

/-- The relative stage includes the given subpresheaf at every bound. -/
noncomputable def relativeBisimplicialSkeletalStage {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k : ℕ) : Subfunctor (Functor.uncurry.obj X) :=
  A ⊔ bisimplicialSkeletalStage X k

/-- The relative stages increase with the total degree bound. -/
theorem relativeBisimplicialSkeletalStage_mono {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) :
    Monotone (relativeBisimplicialSkeletalStage A) :=
  fun _ _ h ↦ sup_le_sup_left (bisimplicialSkeletalStage_mono X h) _

/-- The relative sequence begins at the given subpresheaf. -/
theorem relativeBisimplicialSkeletalStage_zero {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) :
    relativeBisimplicialSkeletalStage A 0 = A := by
  apply le_antisymm
  · intro j x hx
    rcases hx with hx | hx
    · exact hx
    · exact (Nat.not_lt_zero _ hx).elim
  · exact le_sup_left

set_option backward.isDefEq.respectTransparency false in
/-- The uncurried presheaf action is the actual simultaneous restriction. -/
theorem uncurry_map_eq_biSimplexRestrict {X : BisimplicialSet.{u}} {m n p q : SimplexCategory}
    (h : p ⟶ m) (v : q ⟶ n) (x : (X.obj (op m)).obj (op n)) :
    (Functor.uncurry.obj X).map ((h.op, v.op) : (op m, op n) ⟶ (op p, op q)) x = biSimplexRestrict h v x :=
  (ConcreteCategory.congr_hom ((X.map h.op).naturality v.op) x).symm

set_option backward.isDefEq.respectTransparency false in
/-- The original subpresheaf contains the generator exactly when it contains its double degeneracy. -/
theorem biSimplexRestrict_mem_iff_of_epi {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) {m n p q : SimplexCategory}
    (h : p ⟶ m) (v : q ⟶ n) [Epi h] [Epi v] (x : (X.obj (op m)).obj (op n)) :
    biSimplexRestrict h v x ∈ A.obj (op p, op q) ↔ x ∈ A.obj (op m, op n) := by
  constructor
  · intro hx
    obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi h
    obtain ⟨⟨t⟩⟩ := isSplitEpi_of_epi v
    have hy := A.map ((s.section_.op, t.section_.op) : (op p, op q) ⟶ (op m, op n)) hx
    change (Functor.uncurry.obj X).map ((s.section_.op, t.section_.op) : (op p, op q) ⟶ (op m, op n))
      (biSimplexRestrict h v x) ∈ A.obj (op m, op n) at hy
    rw [uncurry_map_eq_biSimplexRestrict s.section_ t.section_, biSimplexRestrict_comp, s.id, t.id] at hy
    simpa [biSimplexRestrict] using hy
  · intro hx
    have hy := A.map ((h.op, v.op) : (op m, op n) ⟶ (op p, op q)) hx
    change (Functor.uncurry.obj X).map ((h.op, v.op) : (op m, op n) ⟶ (op p, op q)) x ∈ A.obj (op p, op q) at hy
    rwa [uncurry_map_eq_biSimplexRestrict] at hy

set_option backward.isDefEq.respectTransparency false in
/-- A new bisimplex has a unique missing generator of the indicated total degree. -/
noncomputable def relativeBisimplicialSkeletalStageSuccEquiv {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k m n : ℕ) :
    {d : BiDegeneracy X m n //
      d.horizontalDegree + d.verticalDegree = k ∧
        d.simplex ∉ A.obj (op ⦋d.horizontalDegree⦌, op ⦋d.verticalDegree⦌)} ≃
    {x : BiSimplex X m n //
      x ∈ (relativeBisimplicialSkeletalStage A (k + 1)).obj (op ⦋m⦌, op ⦋n⦌) ∧
        x ∉ (relativeBisimplicialSkeletalStage A k).obj (op ⦋m⦌, op ⦋n⦌)} := by
  apply (biDegeneracyEquiv X m n).subtypeEquiv
  intro d
  change d.horizontalDegree + d.verticalDegree = k ∧
    d.simplex ∉ A.obj (op ⦋d.horizontalDegree⦌, op ⦋d.verticalDegree⦌) ↔
    (d.expand ∈ A.obj (op ⦋m⦌, op ⦋n⦌) ∨ biSimplexDegree d.expand < k + 1) ∧
      ¬ (d.expand ∈ A.obj (op ⦋m⦌, op ⦋n⦌) ∨ biSimplexDegree d.expand < k)
  have hA : d.expand ∈ A.obj (op ⦋m⦌, op ⦋n⦌) ↔
      d.simplex ∈ A.obj (op ⦋d.horizontalDegree⦌, op ⦋d.verticalDegree⦌) :=
    biSimplexRestrict_mem_iff_of_epi A d.horizontal d.vertical d.simplex
  rw [hA, biSimplexDegree_expand]
  by_cases hm : d.simplex ∈ A.obj (op ⦋d.horizontalDegree⦌, op ⦋d.verticalDegree⦌)
  · simp [hm]
  · simp only [hm, not_false_eq_true, and_true, false_or]
    omega

set_option backward.isDefEq.respectTransparency false in
/-- The exterior boundary of a characteristic cell already lies in the preceding stage. -/
theorem relativeBisimplicialSkeletalStage_characteristic_mem_of_boundary {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) {m n p q : ℕ}
    (x : BiSimplex X m n) (a : (Δ[m] : SSet.{u}).obj (op ⦋p⦌))
    (b : (Δ[n] : SSet.{u}).obj (op ⦋q⦌))
    (h : a ∈ (SSet.boundary m).obj (op ⦋p⦌) ∨ b ∈ (SSet.boundary n).obj (op ⦋q⦌)) :
    (((biSimplexCharacteristic x).app (op ⦋p⦌)).app (op ⦋q⦌) (a, b)) ∈
      (relativeBisimplicialSkeletalStage A (m + n)).obj (op ⦋p⦌, op ⦋q⦌) :=
  Or.inr (biSimplexDegree_characteristic_lt_of_boundary x a b h)

/-- The successor equivalence evaluates by the actual characteristic map of its generator. -/
theorem relativeBisimplicialSkeletalStageSuccEquiv_apply_val {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k m n : ℕ)
    (d : {e : BiDegeneracy X m n // e.horizontalDegree + e.verticalDegree = k ∧
      e.simplex ∉ A.obj (op ⦋e.horizontalDegree⦌, op ⦋e.verticalDegree⦌)}) :
    ((relativeBisimplicialSkeletalStageSuccEquiv A k m n) d).1 =
      (((biSimplexCharacteristic d.1.simplex).app (op ⦋m⦌)).app (op ⦋n⦌))
        (SSet.stdSimplex.objEquiv.symm d.1.horizontal, SSet.stdSimplex.objEquiv.symm d.1.vertical) :=
  (biSimplexCharacteristic_app d.1.simplex d.1.horizontal d.1.vertical).symm

/-- The bi-nondegenerate generators outside the given subpresheaf
whose bidegrees sum to the indicated degree. -/
structure RelativeBisimplicialCell {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k : ℕ) where
  horizontalDegree : ℕ
  verticalDegree : ℕ
  simplex : BiSimplex X horizontalDegree verticalDegree
  nondegenerate : IsBiNondegenerate X simplex
  totalDegree : horizontalDegree + verticalDegree = k
  missing : simplex ∉ A.obj (op ⦋horizontalDegree⦌, op ⦋verticalDegree⦌)

/-- The exterior standard simplex as an uncurried presheaf. -/
abbrev exteriorStdPresheaf (m n : ℕ) :
    SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u :=
  Functor.uncurry.obj ((externalStandardSimplex n).obj (Δ[m] : SSet.{u}))

/-- The pointwise disjoint sum of a family of bisimplicial presheaves. -/
def bisimplicialPresheafSum {J : Type u}
    (F : J → SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u) :
    SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u where
  obj j := Σ c, (F c).obj j
  map f := ↾fun z ↦ ⟨z.1, (F z.1).map f z.2⟩
  map_id j := by
    apply ConcreteCategory.hom_ext
    rintro ⟨c, x⟩
    change (⟨c, (F c).map (𝟙 j) x⟩ : Σ c, (F c).obj j) = ⟨c, x⟩
    rw [(F c).map_id]
    rfl
  map_comp {j j' j''} f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨c, x⟩
    change (⟨c, (F c).map (f ≫ g) x⟩ : Σ c, (F c).obj j'') =
      ⟨c, (F c).map g ((F c).map f x)⟩
    rw [(F c).map_comp]
    rfl

/-- The map out of the pointwise disjoint sum with the given component maps. -/
def bisimplicialPresheafSumDesc {J : Type u}
    {F : J → SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u}
    {G : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u} (g : ∀ c, F c ⟶ G) :
    bisimplicialPresheafSum F ⟶ G where
  app j := ↾fun z ↦ (g z.1).app j z.2
  naturality j j' f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨c, x⟩
    exact NatTrans.naturality_apply (g c) f x

/-- The pointwise coproduct of exterior simplices indexed by the relative cells. -/
abbrev relativeBisimplicialCellSum {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k : ℕ) :
    SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u :=
  bisimplicialPresheafSum (fun c : RelativeBisimplicialCell A k ↦
    exteriorStdPresheaf c.horizontalDegree c.verticalDegree)

/-- The map of the coproduct given by the characteristic map of each generator. -/
def relativeBisimplicialCellSumMap {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k : ℕ) :
    relativeBisimplicialCellSum A k ⟶ Functor.uncurry.obj X :=
  bisimplicialPresheafSumDesc (fun c ↦ Functor.uncurry.map (biSimplexCharacteristic c.simplex))

/-- The cofan whose vertex is the actual coproduct of the exterior cells. -/
def relativeBisimplicialCellCofan {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k : ℕ) :
    Cofan (fun c : RelativeBisimplicialCell A k ↦ exteriorStdPresheaf c.horizontalDegree c.verticalDegree) :=
  Cofan.mk (relativeBisimplicialCellSum A k) fun c ↦
    { app _j := ↾fun x ↦ ⟨c, x⟩
      naturality _ _ _ := rfl }

/-- The exterior-cell cofan is colimiting. -/
def relativeBisimplicialCellCofan_isColimit {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k : ℕ) :
    IsColimit (relativeBisimplicialCellCofan A k) := by
  refine Cofan.IsColimit.mk _ (fun s ↦ bisimplicialPresheafSumDesc s.inj) ?_ ?_
  · intro s c
    ext _j x
    rfl
  · intro s f hf
    ext j z
    rcases z with ⟨c, x⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hf c) j) x

set_option backward.isDefEq.respectTransparency false in
private theorem relativeBisimplicialCellSumMap_mem_next {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k p q : ℕ)
    (z : (relativeBisimplicialCellSum A k).obj (op ⦋p⦌, op ⦋q⦌)) :
    (relativeBisimplicialCellSumMap A k).app (op ⦋p⦌, op ⦋q⦌) z ∈
      (relativeBisimplicialSkeletalStage A (k + 1)).obj (op ⦋p⦌, op ⦋q⦌) := by
  rcases z with ⟨c, a, b⟩
  refine Or.inr ?_
  obtain ⟨h, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective a
  obtain ⟨v, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b
  change biSimplexDegree
    (((biSimplexCharacteristic c.simplex).app (op ⦋p⦌)).app (op ⦋q⦌)
      (SSet.stdSimplex.objEquiv.symm h, SSet.stdSimplex.objEquiv.symm v)) < k + 1
  rw [biSimplexCharacteristic_app]
  exact (biSimplexDegree_restrict_le h v c.simplex).trans_lt
    (by rw [biSimplexDegree_of_biNondegenerate c.nondegenerate, c.totalDegree]; exact Nat.lt_succ_self k)

set_option backward.isDefEq.respectTransparency false in
/-- The coproduct characteristic map with its codomain restricted to the next stage. -/
noncomputable def relativeBisimplicialCellSumToNext {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k : ℕ) :
    relativeBisimplicialCellSum A k ⟶ (relativeBisimplicialSkeletalStage A (k + 1)).toFunctor :=
  Subfunctor.lift (relativeBisimplicialCellSumMap A k) (by
    intro j x hx
    obtain ⟨z, rfl⟩ := hx
    exact relativeBisimplicialCellSumMap_mem_next A k j.1.unop.len j.2.unop.len z)

private theorem epi_of_stdSimplex_notMem_boundary {m p : ℕ} (h : ⦋p⦌ ⟶ ⦋m⦌)
    (hm : SSet.stdSimplex.objEquiv.{u}.symm h ∉ (SSet.boundary.{u} m).obj (op ⦋p⦌)) :
    Epi h := by
  rw [SimplexCategory.epi_iff_surjective]
  intro j
  by_contra hj
  exact hm ((SSet.mem_boundary_iff_notMem_range _).2 ⟨j, hj⟩)

/-- The attaching boundary, characterized below by the union of the two exterior boundaries. -/
noncomputable def relativeBisimplicialCellBoundary {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k : ℕ) :
    Subfunctor (relativeBisimplicialCellSum A k) :=
  (relativeBisimplicialSkeletalStage A k).preimage (relativeBisimplicialCellSumMap A k)

set_option backward.isDefEq.respectTransparency false in
/-- The preimage of the previous stage is the union of the actual exterior boundaries. -/
theorem relativeBisimplicialCellBoundary_iff {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k p q : ℕ)
    (z : (relativeBisimplicialCellSum A k).obj (op ⦋p⦌, op ⦋q⦌)) :
    z ∈ (relativeBisimplicialCellBoundary A k).obj (op ⦋p⦌, op ⦋q⦌) ↔
      z.2.1 ∈ (SSet.boundary z.1.horizontalDegree).obj (op ⦋p⦌) ∨
      z.2.2 ∈ (SSet.boundary z.1.verticalDegree).obj (op ⦋q⦌) := by
  rcases z with ⟨c, a, b⟩
  change (((biSimplexCharacteristic c.simplex).app (op ⦋p⦌)).app (op ⦋q⦌) (a, b)) ∈
      (relativeBisimplicialSkeletalStage A k).obj (op ⦋p⦌, op ⦋q⦌) ↔
    a ∈ (SSet.boundary c.horizontalDegree).obj (op ⦋p⦌) ∨
      b ∈ (SSet.boundary c.verticalDegree).obj (op ⦋q⦌)
  constructor
  · intro hz
    by_contra h
    obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective a
    obtain ⟨v, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b
    let : Epi g := epi_of_stdSimplex_notMem_boundary g (fun hg ↦ h (Or.inl hg))
    let : Epi v := epi_of_stdSimplex_notMem_boundary v (fun hv ↦ h (Or.inr hv))
    rcases hz with hz | hz
    · apply c.missing
      apply (biSimplexRestrict_mem_iff_of_epi A g v c.simplex).1
      rw [biSimplexCharacteristic_app] at hz
      exact hz
    · change biSimplexDegree (((biSimplexCharacteristic c.simplex).app (op ⦋p⦌)).app (op ⦋q⦌)
        (SSet.stdSimplex.objEquiv.symm g, SSet.stdSimplex.objEquiv.symm v)) < k at hz
      rw [biSimplexDegree_characteristic_of_epi c.nondegenerate, c.totalDegree] at hz
      exact (Nat.lt_irrefl _ hz).elim
  · intro h
    exact relativeBisimplicialSkeletalStage_mono A c.totalDegree.le _
      (relativeBisimplicialSkeletalStage_characteristic_mem_of_boundary A c.simplex a b h)

/-- The union of the horizontal and vertical exterior boundaries. -/
def exteriorStdBoundary (m n : ℕ) : Subfunctor (exteriorStdPresheaf.{u} m n) where
  obj j := {x | x.1 ∈ (SSet.boundary m).obj j.1 ∨ x.2 ∈ (SSet.boundary n).obj j.2}
  map {U V} f := by
    intro x hx
    change (Δ[m] : SSet.{u}).map f.1 x.1 ∈ (SSet.boundary m).obj V.1 ∨
      (Δ[n] : SSet.{u}).map f.2 x.2 ∈ (SSet.boundary n).obj V.2
    exact hx.imp (fun h ↦ (SSet.boundary m).map f.1 h) (fun h ↦ (SSet.boundary n).map f.2 h)

set_option backward.isDefEq.respectTransparency false in
/-- The cofan of the actual exterior boundaries of the relative cells. -/
noncomputable def relativeBisimplicialCellBoundaryCofan {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k : ℕ) :
    Cofan (fun c : RelativeBisimplicialCell A k ↦
      (exteriorStdBoundary c.horizontalDegree c.verticalDegree).toFunctor) :=
  Cofan.mk (relativeBisimplicialCellBoundary A k).toFunctor fun c ↦
    { app j := ↾fun x ↦ ⟨⟨c, x.1⟩, (relativeBisimplicialCellBoundary_iff A k
        j.1.unop.len j.2.unop.len ⟨c, x.1⟩).2 x.property⟩
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        intro x
        exact Subtype.ext rfl }

set_option backward.isDefEq.respectTransparency false in
/-- The exterior boundaries form the actual boundary coproduct in the attachment square. -/
noncomputable def relativeBisimplicialCellBoundaryCofan_isColimit {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k : ℕ) :
    IsColimit (relativeBisimplicialCellBoundaryCofan A k) := by
  refine Cofan.IsColimit.mk _ (fun s ↦ ?_) ?_ ?_
  · refine { app := ?_, naturality := ?_ }
    · intro j
      exact ↾fun z ↦ (s.inj z.1.1).app j
        ⟨z.1.2, (relativeBisimplicialCellBoundary_iff A k j.1.unop.len j.2.unop.len z.1).1 z.property⟩
    · intro j j' f
      apply ConcreteCategory.hom_ext
      rintro ⟨⟨c, x⟩, hx⟩
      let x' : (exteriorStdBoundary c.horizontalDegree c.verticalDegree).toFunctor.obj j :=
        ⟨x, (relativeBisimplicialCellBoundary_iff A k j.1.unop.len j.2.unop.len ⟨c, x⟩).1 hx⟩
      exact NatTrans.naturality_apply (s.inj c) f x'
  · intro s c
    ext _j x
    rfl
  · intro s f hf
    ext j z
    rcases z with ⟨⟨c, x⟩, hx⟩
    let x' : (exteriorStdBoundary c.horizontalDegree c.verticalDegree).toFunctor.obj j :=
      ⟨x, (relativeBisimplicialCellBoundary_iff A k j.1.unop.len j.2.unop.len ⟨c, x⟩).1 hx⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hf c) j) x'

/-- The actual attaching map from the boundary coproduct into the previous stage. -/
noncomputable def relativeBisimplicialCellAttach {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k : ℕ) :
    (relativeBisimplicialCellBoundary A k).toFunctor ⟶
      (relativeBisimplicialSkeletalStage A k).toFunctor :=
  (relativeBisimplicialSkeletalStage A k).fromPreimage (relativeBisimplicialCellSumMap A k)

private theorem stdSimplex_notMem_boundary_of_epi {m p : ℕ} (h : ⦋p⦌ ⟶ ⦋m⦌) [Epi h] :
    SSet.stdSimplex.objEquiv.{u}.symm h ∉ (SSet.boundary.{u} m).obj (op ⦋p⦌) := by
  intro hh
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range _).1 hh
  exact hj ((SimplexCategory.epi_iff_surjective).1 (inferInstance : Epi h) j)

private abbrev RelativeCellDegeneracy {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k p q : ℕ) :=
  {d : BiDegeneracy X p q // d.horizontalDegree + d.verticalDegree = k ∧
    d.simplex ∉ A.obj (op ⦋d.horizontalDegree⦌, op ⦋d.verticalDegree⦌)}

private abbrev RelativeCellInterior {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k p q : ℕ) :=
  {z : (relativeBisimplicialCellSum A k).obj (op ⦋p⦌, op ⦋q⦌) //
    z ∉ (relativeBisimplicialCellBoundary A k).obj (op ⦋p⦌, op ⦋q⦌)}

set_option backward.isDefEq.respectTransparency false in
private def relativeCellDegeneracyToInterior {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k p q : ℕ)
    (d : RelativeCellDegeneracy A k p q) : RelativeCellInterior A k p q := by
  let c : RelativeBisimplicialCell A k :=
    ⟨d.1.horizontalDegree, d.1.verticalDegree, d.1.simplex, d.1.nondegenerate, d.2.1, d.2.2⟩
  let z : (relativeBisimplicialCellSum A k).obj (op ⦋p⦌, op ⦋q⦌) :=
    ⟨c, SSet.stdSimplex.objEquiv.symm d.1.horizontal, SSet.stdSimplex.objEquiv.symm d.1.vertical⟩
  refine ⟨z, fun h ↦ ?_⟩
  rcases (relativeBisimplicialCellBoundary_iff A k p q z).1 h with h₁ | h₂
  · exact stdSimplex_notMem_boundary_of_epi d.1.horizontal h₁
  · exact stdSimplex_notMem_boundary_of_epi d.1.vertical h₂

set_option backward.isDefEq.respectTransparency false in
private def relativeCellInteriorToDegeneracy {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k p q : ℕ)
    (z : RelativeCellInterior A k p q) : RelativeCellDegeneracy A k p q := by
  let c := z.1.1
  let h := SSet.stdSimplex.objEquiv z.1.2.1
  let v := SSet.stdSimplex.objEquiv z.1.2.2
  have hn : ¬ (z.1.2.1 ∈ (SSet.boundary c.horizontalDegree).obj (op ⦋p⦌) ∨
      z.1.2.2 ∈ (SSet.boundary c.verticalDegree).obj (op ⦋q⦌)) :=
    fun h ↦ z.2 ((relativeBisimplicialCellBoundary_iff A k p q z.1).2 h)
  let : Epi h := epi_of_stdSimplex_notMem_boundary h (by
    dsimp [h]
    rw [Equiv.symm_apply_apply]
    exact fun hh ↦ hn (Or.inl hh))
  let : Epi v := epi_of_stdSimplex_notMem_boundary v (by
    dsimp [v]
    rw [Equiv.symm_apply_apply]
    exact fun hv ↦ hn (Or.inr hv))
  exact ⟨⟨c.horizontalDegree, c.verticalDegree, h, v, inferInstance, inferInstance, c.simplex, c.nondegenerate⟩,
    c.totalDegree, c.missing⟩

set_option backward.isDefEq.respectTransparency false in
private def relativeCellDegeneracyEquiv {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k p q : ℕ) :
    RelativeCellDegeneracy A k p q ≃ RelativeCellInterior A k p q where
  toFun := relativeCellDegeneracyToInterior A k p q
  invFun := relativeCellInteriorToDegeneracy A k p q
  left_inv d := by
    obtain ⟨⟨m, n, h, v, hh, hv, x, hx⟩, rfl, hm⟩ := d
    apply Subtype.ext
    simp [relativeCellDegeneracyToInterior, relativeCellInteriorToDegeneracy]
  right_inv z := by
    obtain ⟨⟨⟨m, n, x, hx, rfl, hm⟩, a, b⟩, hab⟩ := z
    apply Subtype.ext
    simp [relativeCellDegeneracyToInterior, relativeCellInteriorToDegeneracy]

set_option backward.isDefEq.respectTransparency false in
private theorem relativeCellDegeneracyToInterior_app {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k p q : ℕ)
    (d : RelativeCellDegeneracy A k p q) :
    (relativeBisimplicialCellSumMap A k).app (op ⦋p⦌, op ⦋q⦌)
      (relativeCellDegeneracyToInterior A k p q d).1 = d.1.expand :=
  biSimplexCharacteristic_app d.1.simplex d.1.horizontal d.1.vertical

set_option backward.isDefEq.respectTransparency false in
/-- In degree k the exterior cells attach to the previous relative skeletal stage
along the union of their two exterior boundaries. -/
theorem isPushout_relativeBisimplicialSkeletalStage {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) (k : ℕ) :
    IsPushout (relativeBisimplicialCellAttach A k) (relativeBisimplicialCellBoundary A k).ι
      (Subfunctor.homOfLe (relativeBisimplicialSkeletalStage_mono A (Nat.le_succ k)))
      (relativeBisimplicialCellSumToNext A k) := by
  apply IsPushout.of_forall_isPushout_app
  intro j
  let p := j.1.unop.len
  let q := j.2.unop.len
  let L := relativeBisimplicialSkeletalStage A k
  let U := relativeBisimplicialSkeletalStage A (k + 1)
  let B := relativeBisimplicialCellBoundary A k
  let χ := relativeBisimplicialCellSumMap A k
  let t := (relativeBisimplicialCellAttach A k).app j
  let l := B.ι.app j
  let r := (Subfunctor.homOfLe (relativeBisimplicialSkeletalStage_mono A (Nat.le_succ k))).app j
  let b := (relativeBisimplicialCellSumToNext A k).app j
  change IsPushout t l r b
  have hpb : IsPullback t l r b := by
    apply (Types.isPullback_iff t r l b).2
    refine ⟨?_, ?_, ?_⟩
    · apply ConcreteCategory.hom_ext
      intro z
      exact Subtype.ext rfl
    · intro x y h
      exact Subtype.ext h.2
    · intro x z h
      have hx : x.1 = χ.app j z :=
        congrArg (fun w : U.toFunctor.obj j ↦ w.1) h
      have hz : z ∈ B.obj j := by
        change χ.app j z ∈ L.obj j
        rw [← hx]
        exact x.property
      let z' : B.toFunctor.obj j := ⟨z, hz⟩
      exact ⟨z', Subtype.ext hx.symm, rfl⟩
  let : Mono r :=
    (NatTrans.mono_iff_mono_app _).1
      (inferInstanceAs (Mono (Subfunctor.homOfLe
        (relativeBisimplicialSkeletalStage_mono A (Nat.le_succ k))))) j
  apply Types.isPushout_of_isPullback_of_mono' hpb
  · apply Set.eq_univ_of_forall
    intro y
    by_cases hy : y.1 ∈ L.obj j
    · exact Or.inl ⟨⟨y.1, hy⟩, Subtype.ext rfl⟩
    · let E := relativeBisimplicialSkeletalStageSuccEquiv A k p q
      let y' := (⟨y.1, y.2, hy⟩ : {x : BiSimplex X p q //
        x ∈ U.obj j ∧ x ∉ L.obj j})
      let d := E.symm y'
      have he : d.1.expand = y.1 := congrArg Subtype.val (E.apply_symm_apply y')
      refine Or.inr ⟨(relativeCellDegeneracyToInterior A k p q d).1, Subtype.ext ?_⟩
      exact (relativeCellDegeneracyToInterior_app A k p q d).trans he
  · intro x y hx hy hxy
    let x' : RelativeCellInterior A k p q := ⟨x, fun h ↦ hx ⟨⟨x, h⟩, rfl⟩⟩
    let y' : RelativeCellInterior A k p q := ⟨y, fun h ↦ hy ⟨⟨y, h⟩, rfl⟩⟩
    let E := relativeCellDegeneracyEquiv A k p q
    have eval (z : RelativeCellInterior A k p q) : χ.app j z.1 = (E.symm z).1.expand :=
      (congrArg (fun w : RelativeCellInterior A k p q ↦ χ.app j w.1) (E.apply_symm_apply z)).symm.trans
        (relativeCellDegeneracyToInterior_app A k p q (E.symm z))
    have he : (E.symm x').1.expand = (E.symm y').1.expand :=
      (eval x').symm.trans ((congrArg (fun w : U.toFunctor.obj j ↦ w.1) hxy).trans (eval y'))
    exact congrArg Subtype.val (E.symm.injective
      (Subtype.ext ((BiDegeneracy.expand_bijective X p q).1 he)))

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero cells attach along the empty boundary. -/
theorem relativeBisimplicialCellBoundary_zero {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) :
    relativeBisimplicialCellBoundary A 0 = ⊥ := by
  apply bot_unique
  intro j z hz
  have h := (relativeBisimplicialCellBoundary_iff A 0 j.1.unop.len j.2.unop.len z).1 hz
  rcases z with ⟨⟨m, n, x, hx, hmn, hm⟩, a, b⟩
  have em : m = 0 := by omega
  have en : n = 0 := by omega
  subst m
  subst n
  rcases h with h | h <;> simp [SSet.boundary_zero] at h

-- Begin with the subpresheaf of degree-zero simplices in an exterior
-- square. It already contains the vertex used here. The top square
-- remains a missing relative cell, and the actual attachment is a pushout.
set_option backward.isDefEq.respectTransparency false in
example :
    let K := (Δ[1] : SSet.{0})
    let X := (simplicialSpaceExternalProduct.obj K).obj K
    let A := bisimplicialSkeletalStage X 1
    let s := SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ (n := 0) 0)
    (s, s) ∈ A.obj (op ⦋0⦌, op ⦋0⦌) ∧
      Nonempty (RelativeBisimplicialCell A 2) ∧
      IsPushout (relativeBisimplicialCellAttach A 2) (relativeBisimplicialCellBoundary A 2).ι
        (Subfunctor.homOfLe (relativeBisimplicialSkeletalStage_mono A (Nat.le_succ 2)))
        (relativeBisimplicialCellSumToNext A 2) := by
  intro K X A s
  let z : K.obj (op ⦋1⦌) := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let x : BiSimplex X 1 1 := (z, z)
  let fst : horizontalColumn X (op ⦋1⦌) ⟶ K :=
    { app _j := ↾Prod.fst
      naturality _ _ _ := rfl }
  let snd : X.obj (op ⦋1⦌) ⟶ K :=
    { app _j := ↾Prod.snd
      naturality _ _ _ := rfl }
  have hz : z ∈ K.nonDegenerate 1 := SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1
  have hx : IsBiNondegenerate X x :=
    ⟨SSet.nonDegenerate_of_app_apply fst hz, SSet.nonDegenerate_of_app_apply snd hz⟩
  refine ⟨?_, ⟨⟨1, 1, x, hx, rfl, ?_⟩⟩, isPushout_relativeBisimplicialSkeletalStage A 2⟩
  · change biSimplexDegree (X := X) (m := 0) (n := 0) (s, s) < 1
    exact (biSimplexDegree_le_bidegree _).trans_lt (by decide)
  · change ¬ biSimplexDegree x < 1
    rw [biSimplexDegree_of_biNondegenerate hx]
    decide

end LeanFormalizations.CompleteSegalSpaces
