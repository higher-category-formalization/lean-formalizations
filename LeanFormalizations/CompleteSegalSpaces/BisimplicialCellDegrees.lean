module

public import LeanFormalizations.CompleteSegalSpaces.BisimplicialDegeneracies
public import LeanFormalizations.CompleteSegalSpaces.VerticalSimplexAdjunction

import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting

/-!
# Total degree and characteristic maps of bisimplicial cells

The total degree of a bisimplex is the sum of the two dimensions
of its unique generator that is nondegenerate in both directions.
Restriction cannot increase this degree, and a bisimplicial
monomorphism preserves it. A characteristic map carries a face in
either axis to smaller degree, while a pair of degeneracies keeps
the degree of its nondegenerate generator.
-/

@[expose] public section

open CategoryTheory Functor Limits Opposite
open scoped Simplicial

universe u
namespace LeanFormalizations.CompleteSegalSpaces

variable {X : BisimplicialSet.{u}}

/-- Restrict a bisimplex along one map in each simplicial direction. -/
def biSimplexRestrict {m n p q : SimplexCategory}
    (h : p ⟶ m) (v : q ⟶ n) (x : (X.obj (op m)).obj (op n)) :
    (X.obj (op p)).obj (op q) :=
  (X.map h.op).app (op q) ((X.obj (op m)).map v.op x)

/-- Successive restrictions agree with restriction along the two composites. -/
theorem biSimplexRestrict_comp {m n p q r s : SimplexCategory}
    (h : p ⟶ m) (v : q ⟶ n) (h' : r ⟶ p) (v' : s ⟶ q)
    (x : (X.obj (op m)).obj (op n)) :
    biSimplexRestrict h' v' (biSimplexRestrict h v x) =
      biSimplexRestrict (h' ≫ h) (v' ≫ v) x := by
  simp only [biSimplexRestrict, op_comp, Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [← NatTrans.naturality_apply]

/-- The equivalence between formal double degeneracies and actual bisimplices. -/
noncomputable def biDegeneracyEquiv (X : BisimplicialSet.{u}) (m n : ℕ) :
    BiDegeneracy X m n ≃ BiSimplex X m n :=
  Equiv.ofBijective _ (BiDegeneracy.expand_bijective X m n)

/-- The sum of the two degrees of the unique generator nondegenerate in both directions. -/
noncomputable def biSimplexDegree {m n : ℕ} (x : BiSimplex X m n) : ℕ :=
  let d := (biDegeneracyEquiv X m n).symm x
  d.horizontalDegree + d.verticalDegree

/-- An expansion has the total degree of its generator. -/
theorem biSimplexDegree_expand {m n : ℕ} (d : BiDegeneracy X m n) :
    biSimplexDegree d.expand = d.horizontalDegree + d.verticalDegree := by
  unfold biSimplexDegree
  change
    ((biDegeneracyEquiv X m n).symm ((biDegeneracyEquiv X m n) d)).horizontalDegree +
      ((biDegeneracyEquiv X m n).symm ((biDegeneracyEquiv X m n) d)).verticalDegree = _
  rw [Equiv.symm_apply_apply]

/-- The total degree is bounded by the sum of the ambient dimensions. -/
theorem biSimplexDegree_le_bidegree {m n : ℕ} (x : BiSimplex X m n) :
    biSimplexDegree x ≤ m + n := by
  let d := (biDegeneracyEquiv X m n).symm x
  exact Nat.add_le_add (SimplexCategory.len_le_of_epi d.horizontal)
    (SimplexCategory.len_le_of_epi d.vertical)

set_option backward.isDefEq.respectTransparency false in
/-- Applying two degeneracies leaves the total degree unchanged. -/
theorem biSimplexDegree_restrict_of_epi {m n p q : ℕ} (h : ⦋p⦌ ⟶ ⦋m⦌) (v : ⦋q⦌ ⟶ ⦋n⦌)
    [Epi h] [Epi v] (x : BiSimplex X m n) :
    biSimplexDegree (biSimplexRestrict h v x) = biSimplexDegree x := by
  let d := (biDegeneracyEquiv X m n).symm x
  let d' : BiDegeneracy X p q :=
    ⟨d.horizontalDegree, d.verticalDegree, h ≫ d.horizontal, v ≫ d.vertical,
      inferInstance, inferInstance, d.simplex, d.nondegenerate⟩
  have hd : d'.expand = biSimplexRestrict h v x := by
    change biSimplexRestrict (h ≫ d.horizontal) (v ≫ d.vertical) d.simplex = _
    rw [← biSimplexRestrict_comp]
    change biSimplexRestrict h v ((biDegeneracyEquiv X m n) d) = _
    rw [Equiv.apply_symm_apply]
  rw [← hd, biSimplexDegree_expand]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restriction factors through the two images, bounding its total degree. -/
theorem biSimplexDegree_restrict_le_images {m n p q : ℕ} (h : ⦋p⦌ ⟶ ⦋m⦌)
    (v : ⦋q⦌ ⟶ ⦋n⦌) (x : BiSimplex X m n) :
    biSimplexDegree (biSimplexRestrict h v x) ≤ (image h).len + (image v).len := by
  let a := (image h).len
  let b := (image v).len
  let hE : ⦋p⦌ ⟶ ⦋a⦌ := factorThruImage h
  let vE : ⦋q⦌ ⟶ ⦋b⦌ := factorThruImage v
  let hI : ⦋a⦌ ⟶ ⦋m⦌ := image.ι h
  let vI : ⦋b⦌ ⟶ ⦋n⦌ := image.ι v
  let : Epi hE := inferInstanceAs (Epi (factorThruImage h))
  let : Epi vE := inferInstanceAs (Epi (factorThruImage v))
  have hh : hE ≫ hI = h := image.fac h
  have hv : vE ≫ vI = v := image.fac v
  have e := biSimplexDegree_restrict_of_epi hE vE (biSimplexRestrict hI vI x)
  rw [biSimplexRestrict_comp, hh, hv] at e
  rw [e]
  exact biSimplexDegree_le_bidegree _

/-- A proper face in either direction gives degree strictly below the sum of the target dimensions. -/
theorem biSimplexDegree_restrict_lt_of_not_epi {m n p q : ℕ} (h : ⦋p⦌ ⟶ ⦋m⦌)
    (v : ⦋q⦌ ⟶ ⦋n⦌) (x : BiSimplex X m n) (hi : ¬ Epi h ∨ ¬ Epi v) :
    biSimplexDegree (biSimplexRestrict h v x) < m + n := by
  have hh := SimplexCategory.len_le_of_mono (image.ι h)
  have hv := SimplexCategory.len_le_of_mono (image.ι v)
  have strict {a b : SimplexCategory} (f : a ⟶ b) (hf : ¬ Epi f) :
      (image f).len < b.len := by
    apply SimplexCategory.len_lt_of_mono (image.ι f)
    intro e
    let : IsIso (image.ι f) := (SimplexCategory.isIso_iff_of_mono _).2 (congrArg SimplexCategory.len e.symm)
    exact hf (by rw [← image.fac f]; infer_instance)
  refine (biSimplexDegree_restrict_le_images h v x).trans_lt ?_
  exact hi.elim (fun e ↦ Nat.add_lt_add_of_lt_of_le (strict h e) hv)
    (fun e ↦ Nat.add_lt_add_of_le_of_lt hh (strict v e))

set_option backward.isDefEq.respectTransparency false in
/-- Restriction cannot increase the total degree. -/
theorem biSimplexDegree_restrict_le {m n p q : ℕ} (h : ⦋p⦌ ⟶ ⦋m⦌)
    (v : ⦋q⦌ ⟶ ⦋n⦌) (x : BiSimplex X m n) :
    biSimplexDegree (biSimplexRestrict h v x) ≤ biSimplexDegree x := by
  let d := (biDegeneracyEquiv X m n).symm x
  have hx : d.expand = x := (biDegeneracyEquiv X m n).apply_symm_apply x
  have hr : biSimplexRestrict h v d.expand =
      biSimplexRestrict (h ≫ d.horizontal) (v ≫ d.vertical) d.simplex :=
    biSimplexRestrict_comp d.horizontal d.vertical h v d.simplex
  rw [hx] at hr
  rw [hr]
  exact (biSimplexDegree_restrict_le_images _ _ _).trans
    (Nat.add_le_add (SimplexCategory.len_le_of_mono (image.ι (h ≫ d.horizontal)))
      (SimplexCategory.len_le_of_mono (image.ι (v ≫ d.vertical))))

set_option backward.isDefEq.respectTransparency false in
/-- Bisimplicial maps commute with simultaneous restriction in the two axes. -/
theorem biSimplexRestrict_naturality {Y : BisimplicialSet.{u}} (f : X ⟶ Y)
    {m n p q : SimplexCategory}
    (h : p ⟶ m) (v : q ⟶ n) (x : (X.obj (op m)).obj (op n)) :
    (f.app (op p)).app (op q) (biSimplexRestrict h v x) =
      biSimplexRestrict h v ((f.app (op m)).app (op n) x) := by
  have eh := ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality h.op) (op q))
    ((X.obj (op m)).map v.op x)
  have ev := ConcreteCategory.congr_hom ((f.app (op m)).naturality v.op) x
  exact eh.trans (congrArg ((Y.map h.op).app (op q)) ev)

set_option backward.isDefEq.respectTransparency false in
/-- A bisimplicial monomorphism preserves the degree of the unique generator. -/
theorem biSimplexDegree_of_mono {Y : BisimplicialSet.{u}} (f : X ⟶ Y) [Mono f]
    {m n : ℕ} (x : BiSimplex X m n) :
    biSimplexDegree ((f.app (op ⦋m⦌)).app (op ⦋n⦌) x) = biSimplexDegree x := by
  let d := (biDegeneracyEquiv X m n).symm x
  let e : BiDegeneracy Y m n :=
    ⟨d.horizontalDegree, d.verticalDegree, d.horizontal, d.vertical, inferInstance, inferInstance,
      (f.app (op ⦋d.horizontalDegree⦌)).app (op ⦋d.verticalDegree⦌) d.simplex,
      (isBiNondegenerate_iff_of_mono f d.simplex).2 d.nondegenerate⟩
  have he : e.expand = (f.app (op ⦋m⦌)).app (op ⦋n⦌) x := by
    change biSimplexRestrict d.horizontal d.vertical _ = _
    rw [← biSimplexRestrict_naturality]
    change (f.app (op ⦋m⦌)).app (op ⦋n⦌) ((biDegeneracyEquiv X m n) d) = _
    rw [Equiv.apply_symm_apply]
  rw [← he, biSimplexDegree_expand]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The characteristic map from the exterior simplex of the indicated bidegree. -/
def biSimplexCharacteristic {X : BisimplicialSet.{u}} {m n : ℕ}
    (x : (X.obj (op ⦋m⦌)).obj (op ⦋n⦌)) :
    (externalStandardSimplex.{u} n).obj (Δ[m] : SSet.{u}) ⟶ X :=
  (externalStandardSimplex n).map
    ((SSet.yonedaEquiv (X := horizontalColumn X (op ⦋n⦌))).symm x) ≫
      (verticalSimplexAdjunction n).counit.app X

set_option backward.isDefEq.respectTransparency false in
/-- The characteristic map evaluates by the actual restrictions in both directions. -/
theorem biSimplexCharacteristic_app {X : BisimplicialSet.{u}} {m n p q : ℕ}
    (x : (X.obj (op ⦋m⦌)).obj (op ⦋n⦌)) (h : ⦋p⦌ ⟶ ⦋m⦌) (v : ⦋q⦌ ⟶ ⦋n⦌) :
    ((biSimplexCharacteristic x).app (op ⦋p⦌)).app (op ⦋q⦌)
      (SSet.stdSimplex.objEquiv.symm h, SSet.stdSimplex.objEquiv.symm v) =
    (X.map h.op).app (op ⦋q⦌) ((X.obj (op ⦋m⦌)).map v.op x) := by
  change (((verticalSimplexAdjunction n).counit.app X).app (op ⦋p⦌)).app (op ⦋q⦌)
    ((((SSet.yonedaEquiv (X := horizontalColumn X (op ⦋n⦌))).symm x).app (op ⦋p⦌))
      (SSet.stdSimplex.objEquiv.symm h), SSet.stdSimplex.objEquiv.symm v) = _
  rw [verticalSimplexAdjunction_counit_app_apply, SSet.yonedaEquiv_symm_app_objEquiv_symm,
    SSet.yonedaEquiv_symm_app_objEquiv_symm]
  exact (ConcreteCategory.congr_hom ((X.map h.op).naturality v.op) x).symm

/-- A nondegenerate generator has the sum of its ambient dimensions as degree. -/
theorem biSimplexDegree_of_biNondegenerate {m n : ℕ} {x : BiSimplex X m n}
    (hx : IsBiNondegenerate X x) : biSimplexDegree x = m + n := by
  let d : BiDegeneracy X m n := ⟨m, n, 𝟙 _, 𝟙 _, inferInstance, inferInstance, x, hx⟩
  have hd : d.expand = x := by
    simp [BiDegeneracy.expand, d]
  rw [← hd, biSimplexDegree_expand]

private theorem not_epi_of_stdSimplex_boundary {m p : ℕ} (h : ⦋p⦌ ⟶ ⦋m⦌)
    (hm : SSet.stdSimplex.objEquiv.{u}.symm h ∈ (SSet.boundary.{u} m).obj (op ⦋p⦌)) :
    ¬ Epi h := by
  intro hi
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range _).1 hm
  exact hj ((SimplexCategory.epi_iff_surjective).1 hi j)

set_option backward.isDefEq.respectTransparency false in
/-- The characteristic map sends the exterior boundary below the total dimension of its domain. -/
theorem biSimplexDegree_characteristic_lt_of_boundary {m n p q : ℕ} (x : BiSimplex X m n)
    (a : (Δ[m] : SSet.{u}).obj (op ⦋p⦌)) (b : (Δ[n] : SSet.{u}).obj (op ⦋q⦌))
    (hb : a ∈ (SSet.boundary m).obj (op ⦋p⦌) ∨ b ∈ (SSet.boundary n).obj (op ⦋q⦌)) :
    biSimplexDegree (((biSimplexCharacteristic x).app (op ⦋p⦌)).app (op ⦋q⦌) (a, b)) < m + n := by
  obtain ⟨h, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective a
  obtain ⟨v, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b
  rw [biSimplexCharacteristic_app]
  exact biSimplexDegree_restrict_lt_of_not_epi h v x
    (hb.imp (not_epi_of_stdSimplex_boundary h) (not_epi_of_stdSimplex_boundary v))

set_option backward.isDefEq.respectTransparency false in
/-- The interior of the exterior simplex retains the degree of a bi-nondegenerate generator. -/
theorem biSimplexDegree_characteristic_of_epi {m n p q : ℕ} {x : BiSimplex X m n}
    (hx : IsBiNondegenerate X x) (h : ⦋p⦌ ⟶ ⦋m⦌) (v : ⦋q⦌ ⟶ ⦋n⦌) [Epi h] [Epi v] :
    biSimplexDegree (((biSimplexCharacteristic x).app (op ⦋p⦌)).app (op ⦋q⦌)
      (SSet.stdSimplex.objEquiv.symm h, SSet.stdSimplex.objEquiv.symm v)) = m + n := by
  rw [biSimplexCharacteristic_app, ← biSimplexDegree_of_biNondegenerate hx]
  exact biSimplexDegree_restrict_of_epi h v x

-- A horizontal endpoint lies in the boundary of a square.
-- Two degeneracies of its top square stay in the same total degree.
set_option backward.isDefEq.respectTransparency false in
example :
    let K := (Δ[1] : SSet.{0})
    let W := (simplicialSpaceExternalProduct.obj K).obj K
    let id1 : K.obj (op ⦋1⦌) := SSet.stdSimplex.objEquiv.symm (𝟙 _)
    let x : BiSimplex W 1 1 := (id1, id1)
    let s := SimplexCategory.δ (n := 0) (0 : Fin 2)
    let h := SimplexCategory.σ (n := 1) (0 : Fin 2)
    let v := SimplexCategory.σ (n := 1) (1 : Fin 2)
    biSimplexDegree (((biSimplexCharacteristic x).app (op ⦋0⦌)).app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm s, id1)) < 2 ∧
    biSimplexDegree (((biSimplexCharacteristic x).app (op ⦋2⦌)).app (op ⦋2⦌)
      (SSet.stdSimplex.objEquiv.symm h, SSet.stdSimplex.objEquiv.symm v)) = 2 := by
  intro K W id1 x s h v
  let fst : horizontalColumn W (op ⦋1⦌) ⟶ K :=
    { app a := ↾Prod.fst
      naturality _ _ _ := rfl }
  let snd : W.obj (op ⦋1⦌) ⟶ K :=
    { app a := ↾Prod.snd
      naturality _ _ _ := rfl }
  have hId : id1 ∈ K.nonDegenerate 1 := SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1
  have hx : IsBiNondegenerate W x :=
    ⟨SSet.nonDegenerate_of_app_apply fst hId, SSet.nonDegenerate_of_app_apply snd hId⟩
  have hs : SSet.stdSimplex.objEquiv.{0}.symm s ∈ (SSet.boundary.{0} 1).obj (op ⦋0⦌) := by
    apply (SSet.mem_boundary_iff_notMem_range _).2
    refine ⟨0, ?_⟩
    rintro ⟨a, ha⟩
    have h0 : a = 0 := Fin.eq_zero a
    subst a
    exact (by decide : s.toOrderHom 0 ≠ 0) ha
  exact ⟨biSimplexDegree_characteristic_lt_of_boundary x _ _ (Or.inl hs),
    biSimplexDegree_characteristic_of_epi hx h v⟩

end LeanFormalizations.CompleteSegalSpaces
