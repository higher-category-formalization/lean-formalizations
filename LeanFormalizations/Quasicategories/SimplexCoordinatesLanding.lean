module

public import LeanFormalizations.Quasicategories.SimplexCoordinatesRestriction
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Landing in a prescribed target subcomplex

The ambient ordinal extension of `A → B` need only carry the original `A` into `B`.
For a target covered by closed intervals, a single source generator must land in
one such interval, but two generators may use different intervals. This is the
endpoint test on a bead of a necklace in [HHR §6.1](https://arxiv.org/pdf/2111.00069v2#page=34).
-/

@[expose] public section
open CategoryTheory Opposite SSet
open scoped Simplicial
universe u v w
namespace LeanFormalizations.Quasicategories.SimplexCoordinate
variable {m n p : ℕ} (A : (Δ[m] : SSet.{u}).Subcomplex) (B : (Δ[n] : SSet.{u}).Subcomplex)

/-- Which part of the ambient simplex must be carried to the specified target. -/
abbrev Fits (θ : ⦋m⦌ ⟶ ⦋n⦌) := A ≤ B.preimage (stdSimplex.map θ)

def toOrdinal (h : ContainsSpine A) (f : (A : SSet.{u}) ⟶ (B : SSet.{u})) : ⦋m⦌ ⟶ ⦋n⦌ := ordinal A h (f ≫ B.ι)

@[reassoc] theorem toOrdinal_fac (h : ContainsSpine A) (f : (A : SSet.{u}) ⟶ (B : SSet.{u})) :
    A.ι ≫ stdSimplex.map (toOrdinal A B h f) = f ≫ B.ι := (restrictionEquiv A h n).apply_symm_apply _

theorem fits_toOrdinal (h : ContainsSpine A) (f : (A : SSet.{u}) ⟶ (B : SSet.{u})) : Fits A B (toOrdinal A B h f) := by
  intro d z hz
  let x : (A : SSet.{u}).obj d := ⟨z, hz⟩
  change (stdSimplex.map (toOrdinal A B h f)).app d z ∈ B.obj d
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app (toOrdinal_fac A B h f) d) x
  exact eq.symm ▸ (f.app d x).property

/-- Restrict first, then factor that particular domain through the target inclusion. -/
def fromOrdinal (θ : ⦋m⦌ ⟶ ⦋n⦌) (h : Fits A B θ) : (A : SSet.{u}) ⟶ (B : SSet.{u}) :=
  Subcomplex.lift (restrict A θ) (by rintro d z ⟨a, rfl⟩; exact h d a.property)

@[reassoc] theorem fromOrdinal_fac (θ : ⦋m⦌ ⟶ ⦋n⦌) (h : Fits A B θ) :
    fromOrdinal A B θ h ≫ B.ι = A.ι ≫ stdSimplex.map θ := rfl

/-- Read all maps of the two displayed subcomplexes as ordinal maps with a landing condition. -/
def mapsEquiv (h : ContainsSpine A) : ((A : SSet.{u}) ⟶ (B : SSet.{u})) ≃ {θ : ⦋m⦌ ⟶ ⦋n⦌ // Fits A B θ} where
  toFun f := ⟨_, fits_toOrdinal A B h f⟩
  invFun θ := fromOrdinal A B θ.val θ.property
  left_inv f := (cancel_mono B.ι).1 ((fromOrdinal_fac ..).trans (toOrdinal_fac A B h f))
  right_inv θ := Subtype.ext ((restrictionEquiv A h n).symm_apply_apply θ.val)

/-- The ambient ordinal computes each original simplex in the target subcomplex. -/
theorem mapsEquiv_coordinate (h : ContainsSpine A) (f : (A : SSet.{u}) ⟶ (B : SSet.{u}))
    {d : ℕ} (a : (A : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    (f.app (op ⦋d⦌) a).val i = ((mapsEquiv A B h f).val).toOrderHom (a.val i) :=
  ordinal_coordinate A h (f ≫ B.ι) a i

/-- The ambient extensions compose as the original maps do. -/
theorem toOrdinal_comp (C : (Δ[p] : SSet.{u}).Subcomplex) (ha : ContainsSpine A) (hb : ContainsSpine B)
    (f : (A : SSet.{u}) ⟶ (B : SSet.{u})) (g : (B : SSet.{u}) ⟶ (C : SSet.{u})) :
    toOrdinal A C ha (f ≫ g) = toOrdinal A B ha f ≫ toOrdinal B C hb g := by
  apply (restrictionEquiv A ha p).injective
  change A.ι ≫ stdSimplex.map _ = A.ι ≫ stdSimplex.map _
  rw [toOrdinal_fac, Functor.map_comp, ← Category.assoc, toOrdinal_fac]
  simp only [Category.assoc, toOrdinal_fac]

/-- The union of the supplied interval faces (no disjointness or non-emptiness required). -/
def cover {J : Type w} (lo hi : J → Fin (n + 1)) : (Δ[n] : SSet.{u}).Subcomplex :=
  ⨆ j, stdSimplex.face (Finset.Icc (lo j) (hi j))

theorem mem_cover_iff {J : Type w} (lo hi : J → Fin (n + 1)) {d : ℕ} (y : (Δ[n] : SSet.{u}) _⦋d⦌) :
    y ∈ (cover lo hi).obj _ ↔ ∃ j, lo j ≤ y 0 ∧ y (Fin.last d) ≤ hi j := by
  simp only [cover, Subfunctor.iSup_obj, Set.mem_iUnion, stdSimplex.mem_face_iff, Finset.mem_Icc]
  refine exists_congr fun j ↦ ⟨fun h ↦ ⟨(h 0).1, (h (Fin.last d)).2⟩, ?_⟩
  rintro ⟨hl, hr⟩ i
  exact ⟨hl.trans (stdSimplex.monotone_apply y (Fin.zero_le i)), (stdSimplex.monotone_apply y (Fin.le_last i)).trans hr⟩

/-- Test one target bead at a time on the two endpoint labels of every source generator. -/
theorem fits_cover_iff {I : Type v} {d : I → ℕ} (s : ∀ i, (Δ[m] : SSet.{u}) _⦋d i⦌)
    (hs : A = ⨆ i, Subcomplex.ofSimplex (s i)) {J : Type w} (lo hi : J → Fin (n + 1)) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    Fits A (cover lo hi) θ ↔ ∀ i, ∃ j, lo j ≤ θ.toOrderHom (s i 0) ∧ θ.toOrderHom (s i (Fin.last _)) ≤ hi j := by
  rw [Fits, hs, iSup_le_iff]; apply forall_congr'; intro i
  rw [Subcomplex.ofSimplex_le_iff]
  exact mem_cover_iff lo hi ((stdSimplex.map θ).app _ (s i))

/-- In the generator presentation the independent interval witnesses are exactly
what is needed to recover the map to the target subcomplex. -/
def coveredMaps (h : ContainsSpine A) {I : Type v} {d : I → ℕ} (s : ∀ i, (Δ[m] : SSet.{u}) _⦋d i⦌)
    (hs : A = ⨆ i, Subcomplex.ofSimplex (s i)) {J : Type w} (lo hi : J → Fin (n + 1)) :
    ((A : SSet.{u}) ⟶ (cover lo hi : SSet.{u})) ≃
      {θ : ⦋m⦌ ⟶ ⦋n⦌ // ∀ i, ∃ j, lo j ≤ θ.toOrderHom (s i 0) ∧ θ.toOrderHom (s i (Fin.last _)) ≤ hi j} :=
  (mapsEquiv A (cover lo hi) h).trans (Equiv.subtypeEquivRight (fits_cover_iff A s hs lo hi))

end LeanFormalizations.Quasicategories.SimplexCoordinate
