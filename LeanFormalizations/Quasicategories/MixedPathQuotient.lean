module

public import LeanFormalizations.Quasicategories.SubdivisionCollapseQuotient
public import LeanFormalizations.Quasicategories.RightMappingComparison
public import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Mixed paths modulo precomposition

In the [description of Q in HTT §2.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L261-L283)
the initial block of a cone collapses to one point. In its simplicial
thickening, delete the final vertex from a path to obtain a nonempty
subset of the initial block. Passing to the quotient of subdivision
exactly imposes invariance under precomposition inside this block.

The degreewise result applies to arbitrary target sets. The comparison
with the coherent realization of the pushout is a separate step.
-/

@[expose] public section

open CategoryTheory Opposite PartialOrder EnrichedCategory
open scoped Simplicial
universe u v

namespace LeanFormalizations.Quasicategories.MixedPathQuotient
noncomputable section

/-- The ordinal [n] in the chosen universe. -/
abbrev Index (n : ℕ) := ULift.{u} (Fin (n + 1))

/-- The simplicial thickening of the cone ordinal [n+1]. -/
abbrev Thickening (n : ℕ) := SimplicialThickening (Index.{u} (n + 1))

/-- A vertex in the initial block. -/
abbrev pt {n : ℕ} (i : Fin (n + 1)) : Thickening.{u} n := ⟨⟨i.castSucc⟩⟩

/-- The last vertex, outside the initial block. -/
abbrev tip (n : ℕ) : Thickening.{u} n := ⟨⟨Fin.last (n + 1)⟩⟩

variable {n m d : ℕ} {j i : Fin (n + 1)}

open scoped Classical in
/-- Delete the cone point. The starting vertex survives. -/
def pathPrefix (p : pt.{u} i ⟶ tip n) : NonemptyFiniteChains (Index.{u} n) where
  finset := Finset.univ.filter fun k ↦ ULift.up k.down.castSucc ∈ p.I
  nonempty := ⟨⟨i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.left⟩⟩
  comparable _ _ := le_total _ _

theorem mem_prefix (p : pt.{u} i ⟶ tip n) (k : Fin (n + 1)) :
    ULift.up k ∈ (pathPrefix p).finset ↔ ULift.up k.castSucc ∈ p.I := by
  simp [pathPrefix]

/-- Deleting the tip respects inclusions of paths. -/
def prefixes (i : Fin (n + 1)) : (pt.{u} i ⟶ tip n) ⥤ NonemptyFiniteChains (Index.{u} n) where
  obj := pathPrefix
  map {p q} h := homOfLE (by
    rw [NonemptyFiniteChains.le_iff]
    rintro ⟨k⟩ hk
    exact (mem_prefix q k).mpr (h.1.1.1 ((mem_prefix p k).mp hk)))

/-- The simplicial map recording the chain of path prefixes. -/
def chain (i : Fin (n + 1)) :
    (pt.{u} i ⟶[SSet.{u}] tip n) ⟶ SimplexCategory.sd.obj ⦋n⦌ :=
  nerveMap (prefixes i)

-- Actual enriched composition unions the paths. The earlier path can
-- alter the prefix only below their common endpoint.
theorem precomp_collapse
    (a : (pt.{u} j ⟶[SSet.{u}] pt i) _⦋m⦌)
    (b : (pt.{u} i ⟶[SSet.{u}] tip n) _⦋m⦌) :
    SubdivisionCollapse i
      ((chain j).app (op ⦋m⦌) ((eComp SSet (pt j) (pt i) (tip n)).app (op ⦋m⦌) (a, b)))
      ((chain i).app (op ⦋m⦌) b) := by
  intro l
  let p : pt.{u} j ⟶ pt i := a.obj l
  let q : pt.{u} i ⟶ tip n := b.obj l
  refine ⟨(mem_prefix (p ≫ q) i).mpr (Or.inr q.left), (mem_prefix q i).mpr q.left, ?_⟩
  intro k hk
  change ULift.up k ∈ (pathPrefix (p ≫ q)).finset ↔ ULift.up k ∈ (pathPrefix q).finset
  rw [mem_prefix, mem_prefix]
  refine ⟨?_, fun h ↦ Or.inr h⟩
  rintro (h | h)
  · exact (hk.not_ge (Fin.castSucc_le_castSucc_iff.mp (p.le_right _ h))).elim
  · exact h

/-- The class of the path with its final vertex deleted. -/
def toQuotient (i : Fin (n + 1)) :
    (pt.{u} i ⟶[SSet.{u}] tip n) ⟶ subdivisionCollapseQuotient.obj ⦋n⦌ :=
  chain i ≫ subdivisionCollapseQuotientMap.app ⦋n⦌

theorem precomp_class
    (a : (pt.{u} j ⟶[SSet.{u}] pt i) _⦋m⦌)
    (b : (pt.{u} i ⟶[SSet.{u}] tip n) _⦋m⦌) :
    (toQuotient j).app (op ⦋m⦌) ((eComp SSet (pt j) (pt i) (tip n)).app (op ⦋m⦌) (a, b)) =
      (toQuotient i).app (op ⦋m⦌) b :=
  SubdivisionCollapseQuotient.mk_eq_iff.mpr ⟨i, precomp_collapse a b⟩

/-- Earlier paths in the initial block can be forgotten. -/
@[reassoc]
theorem precomp_map (j i : Fin (n + 1)) :
    eComp SSet (pt.{u} j) (pt i) (tip n) ≫ toQuotient j =
      CartesianMonoidalCategory.snd _ _ ≫ toQuotient i := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro p
  exact precomp_class p.1 p.2

/-- Take the path between two fixed vertices determined by the subset,
adjoining both endpoints. -/
def between (s : NonemptyFiniteChains (Index.{u} n))
    (a b : Thickening.{u} n) (h : a.as ≤ b.as) : a ⟶ b where
  I := {k | k = a.as ∨ k = b.as ∨
    ∃ t : Fin (n + 1), k = ULift.up t.castSucc ∧ ULift.up t ∈ s.finset ∧ a.as ≤ k ∧ k ≤ b.as}
  left := Or.inl rfl
  right := Or.inr (Or.inl rfl)
  left_le _ := by
    rintro (rfl | rfl | ⟨_, _, _, ht, _⟩)
    exacts [le_rfl, h, ht]
  le_right _ := by
    rintro (rfl | rfl | ⟨_, _, _, _, ht⟩)
    exacts [h, le_rfl, ht]

/-- Taking the segment with chosen endpoints respects inclusions of subsets. -/
def segments (a b : Thickening.{u} n) (h : a.as ≤ b.as) :
    NonemptyFiniteChains (Index.{u} n) ⥤ (a ⟶ b) where
  obj s := between s a b h
  map {s t} f := ⟨⟨⟨by
    rintro k (e | e | ⟨l, e, hl, hk⟩)
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨l, e, (NonemptyFiniteChains.le_iff s t).mp f.le hl, hk⟩)⟩⟩⟩

/-- Adjoin i and the tip and retain all coordinates above i. -/
def suffix (i : Fin (n + 1)) :
    SimplexCategory.sd.{u}.obj ⦋n⦌ ⟶ (pt i ⟶[SSet.{u}] tip n) :=
  nerveMap (segments (pt i) (tip n) (Fin.le_last _))

private def initialPath (i : Fin (n + 1)) :
    SimplexCategory.sd.{u}.obj ⦋n⦌ ⟶ (pt 0 ⟶[SSet.{u}] pt i) :=
  nerveMap (segments (pt 0) (pt i) (Fin.castSucc_le_castSucc_iff.mpr (Fin.zero_le _)))

private theorem mem_between (s : NonemptyFiniteChains (Index.{u} n))
    (a b : Thickening.{u} n) (h : a.as ≤ b.as) (t : Fin (n + 1)) :
    ULift.up t.castSucc ∈ (between s a b h).I ↔
      ULift.up t.castSucc = a.as ∨ ULift.up t.castSucc = b.as ∨
      ULift.up t ∈ s.finset ∧ a.as ≤ ULift.up t.castSucc ∧ ULift.up t.castSucc ≤ b.as := by
  simp [between]

private theorem mem_suffix (s : NonemptyFiniteChains (Index.{u} n))
    (i t : Fin (n + 1)) :
    ULift.up t.castSucc ∈ ((segments (pt i) (tip n) (Fin.le_last _)).obj s).I ↔
      t = i ∨ ULift.up t ∈ s.finset ∧ i ≤ t := by
  change ULift.up t.castSucc ∈ (between s (pt i) (tip n) (Fin.le_last _)).I ↔ _
  rw [mem_between]
  change ULift.up t.castSucc = ULift.up i.castSucc ∨
    ULift.up t.castSucc = ULift.up (Fin.last (n + 1)) ∨
    ULift.up t ∈ s.finset ∧ i.castSucc ≤ t.castSucc ∧ t.castSucc ≤ Fin.last _ ↔ _
  simp [Fin.le_last, Fin.castSucc_ne_last]

private theorem mem_initialPath (s : NonemptyFiniteChains (Index.{u} n))
    (i t : Fin (n + 1)) :
    ULift.up t.castSucc ∈ ((segments (pt 0) (pt i)
      (Fin.castSucc_le_castSucc_iff.mpr (Fin.zero_le _))).obj s).I ↔
      t = 0 ∨ t = i ∨ ULift.up t ∈ s.finset ∧ t ≤ i := by
  change ULift.up t.castSucc ∈ (between s (pt 0) (pt i)
    (Fin.castSucc_le_castSucc_iff.mpr (Fin.zero_le _))).I ↔ _
  rw [mem_between]
  change ULift.up t.castSucc = ULift.up (0 : Fin (n + 1)).castSucc ∨
    ULift.up t.castSucc = ULift.up i.castSucc ∨
    ULift.up t ∈ s.finset ∧ (0 : Fin (n + 1)).castSucc ≤ t.castSucc ∧ t.castSucc ≤ i.castSucc ↔ _
  simp

variable {x y : (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌}

/-- Expanding the chain of a mixed path from its original starting
vertex gives the same path. -/
theorem chain_suffix (i : Fin (n + 1)) : chain.{u} i ≫ suffix i = 𝟙 _ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro b
  refine nerve.ext_of_isThin (C := SimplicialThickening.Path (pt.{u} i).as (tip n).as) (funext fun l ↦ ?_)
  apply SimplicialThickening.hom_ext
  rintro ⟨k⟩
  cases k using Fin.lastCases with
  | last => exact iff_of_true (SimplicialThickening.Path.right _) (b.obj l).right
  | cast t =>
    refine (mem_suffix (pathPrefix (b.obj l)) i t).trans ?_
    rw [mem_prefix]
    refine ⟨?_, fun ht ↦ Or.inr ⟨ht, Fin.castSucc_le_castSucc_iff.mp
      ((b.obj l).left_le _ ht)⟩⟩
    rintro (rfl | ⟨ht, _⟩)
    · exact (b.obj l).left
    · exact ht

/-- If two chains agree above i, they have the same final paths from i. -/
theorem suffix_eq (h : SubdivisionCollapse i x y) :
    (suffix i).app (op ⦋d⦌) x = (suffix i).app (op ⦋d⦌) y := by
  refine nerve.ext_of_isThin (C := SimplicialThickening.Path (pt.{u} i).as (tip n).as) (funext fun l ↦ ?_)
  apply SimplicialThickening.hom_ext
  rintro ⟨k⟩
  cases k using Fin.lastCases with
  | last =>
    exact iff_of_true (SimplicialThickening.Path.right _) (SimplicialThickening.Path.right _)
  | cast t =>
    refine (mem_suffix (x.obj l) i t).trans (Iff.trans ?_ (mem_suffix (y.obj l) i t).symm)
    rcases lt_trichotomy t i with hti | rfl | hit
    · simp [hti.ne, hti.not_ge]
    · simp
    · exact or_congr Iff.rfl (and_congr ((h l).2.2 t hit) Iff.rfl)

/-- Split an expanded chain into two paths at a common coordinate. -/
private theorem split_at (hi : ∀ l, ULift.up i ∈ (x.obj l).finset) :
    (eComp SSet (pt 0) (pt i) (tip n)).app (op ⦋d⦌)
      ((initialPath i).app (op ⦋d⦌) x, (suffix i).app (op ⦋d⦌) x) =
      (suffix 0).app (op ⦋d⦌) x := by
  refine nerve.ext_of_isThin (C := SimplicialThickening.Path (pt.{u} 0).as (tip n).as)
    (funext fun l ↦ ?_)
  apply SimplicialThickening.hom_ext
  rintro ⟨k⟩
  cases k using Fin.lastCases with
  | last =>
    exact iff_of_true (SimplicialThickening.Path.right _) (SimplicialThickening.Path.right _)
  | cast t =>
    refine (or_congr (mem_initialPath (x.obj l) i t) (mem_suffix (x.obj l) i t)).trans
      (Iff.trans ?_ (mem_suffix (x.obj l) 0 t).symm)
    constructor
    · rintro ((e | rfl | ⟨ht, _⟩) | rfl | ⟨ht, _⟩)
      · exact Or.inl e
      · exact Or.inr ⟨hi l, Fin.zero_le _⟩
      · exact Or.inr ⟨ht, Fin.zero_le _⟩
      · exact Or.inr ⟨hi l, Fin.zero_le _⟩
      · exact Or.inr ⟨ht, Fin.zero_le _⟩
    · rintro (e | ⟨ht, _⟩)
      · exact Or.inl (Or.inl e)
      rcases le_total t i with h | h
      · exact Or.inl (Or.inr (Or.inr ⟨ht, h⟩))
      · exact Or.inr (Or.inr ⟨ht, h⟩)

/-- Adjoining zero and the tip represents every quotient class by a
path from zero. Only the coordinate zero can have been added to the
prefix. -/
theorem suffix_zero_toQuotient (n : ℕ) :
    suffix.{u} (0 : Fin (n + 1)) ≫ toQuotient 0 =
      subdivisionCollapseQuotientMap.app ⦋n⦌ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨i, hi⟩ := SubdivisionCollapse.exists_refl x
  refine SubdivisionCollapseQuotient.mk_eq_iff.mpr ⟨i, fun l ↦ ?_⟩
  have h (t : Fin (n + 1)) :=
    (mem_prefix ((segments (pt 0) (tip n) (Fin.le_last _)).obj (x.obj l)) t).trans
      (mem_suffix (x.obj l) 0 t)
  refine ⟨(h i).mpr (Or.inr ⟨(hi l).1, Fin.zero_le _⟩), (hi l).1, fun k hk ↦ (h k).trans ?_⟩
  exact ⟨fun h ↦ h.elim (fun e ↦ ((lt_of_le_of_lt (Fin.zero_le _) hk).ne' e).elim)
    And.left, fun h ↦ Or.inr ⟨h, Fin.zero_le _⟩⟩

instance (n : ℕ) : Epi (toQuotient.{u} (0 : Fin (n + 1))) :=
  epi_of_epi_fac (suffix_zero_toQuotient n)

/-- Every simplex is represented by a path starting at zero. -/
theorem surjective_zero (n d : ℕ) :
    Function.Surjective ((toQuotient.{u} (0 : Fin (n + 1))).app (op ⦋d⦌)) :=
  (epi_iff_surjective _).mp inferInstance

/-- The family is unchanged when a path inside the initial block is
put in front of a mixed path. -/
def Compatible {Z : Type v}
    (φ : ∀ i : Fin (n + 1), (pt.{u} i ⟶[SSet.{u}] tip n) _⦋d⦌ → Z) : Prop :=
  ∀ ⦃j i : Fin (n + 1)⦄ (a : (pt.{u} j ⟶[SSet.{u}] pt i) _⦋d⦌)
    (b : (pt.{u} i ⟶[SSet.{u}] tip n) _⦋d⦌),
    φ j ((eComp SSet (pt j) (pt i) (tip n)).app (op ⦋d⦌) (a, b)) = φ i b

variable {Z : Type v} {φ : ∀ i : Fin (n + 1), (pt.{u} i ⟶[SSet.{u}] tip n) _⦋d⦌ → Z}

private theorem Compatible.at_common (hφ : Compatible φ)
    (hi : ∀ l, ULift.up i ∈ (x.obj l).finset) :
    φ 0 ((suffix 0).app (op ⦋d⦌) x) = φ i ((suffix i).app (op ⦋d⦌) x) :=
  (congrArg (φ 0) (split_at hi).symm).trans (hφ _ _)

private theorem Compatible.independent (hφ : Compatible φ) (h : SubdivisionCollapse i x y) :
    φ 0 ((suffix 0).app (op ⦋d⦌) x) = φ 0 ((suffix 0).app (op ⦋d⦌) y) :=
  (hφ.at_common (i := i) (x := x) (fun l ↦ (h l).1)).trans
    ((congrArg (φ i) (suffix_eq h)).trans
      (hφ.at_common (i := i) (x := y) (fun l ↦ (h l).2.1)).symm)

private theorem Compatible.compute (hφ : Compatible φ) (i : Fin (n + 1))
    (b : (pt.{u} i ⟶[SSet.{u}] tip n) _⦋d⦌) :
    φ 0 ((suffix 0).app (op ⦋d⦌) ((chain i).app (op ⦋d⦌) b)) = φ i b := by
  have hi := hφ.at_common (i := i) (x := (chain i).app (op ⦋d⦌) b)
    (fun l ↦ (mem_prefix (b.obj l) i).mpr (b.obj l).left)
  let P := pt.{u} i ⟶[SSet.{u}] tip n
  have e := congrArg (fun t : P ⟶ P ↦ t.app (op ⦋d⦌) b) (chain_suffix i)
  exact hi.trans (congrArg (φ i) e)

/-- The universal property of mixed paths modulo precomposition in degree d.
The target needs no simplicial structure. -/
theorem existsUnique_degree (hφ : Compatible φ) :
    ∃! g : (subdivisionCollapseQuotient.{u}.obj ⦋n⦌) _⦋d⦌ → Z,
      ∀ (i : Fin (n + 1)) (b : (pt.{u} i ⟶[SSet.{u}] tip n) _⦋d⦌),
        g ((toQuotient i).app (op ⦋d⦌) b) = φ i b := by
  let g : (subdivisionCollapseQuotient.{u}.obj ⦋n⦌) _⦋d⦌ → Z :=
    Quotient.lift (s := subdivisionCollapseSetoid.{u} n d)
      (fun x ↦ φ 0 ((suffix 0).app (op ⦋d⦌) x)) (by
        rintro x y ⟨i, h⟩
        exact hφ.independent h)
  refine ⟨g, hφ.compute, ?_⟩
  intro f hf
  funext q
  obtain ⟨b, rfl⟩ := surjective_zero n d q
  exact (hf 0 b).trans (hφ.compute 0 b).symm

/-- The same universal property among simplicial sets. -/
theorem existsUnique_desc {X : SSet.{u}}
    (f : ∀ i : Fin (n + 1), (pt.{u} i ⟶[SSet.{u}] tip n) ⟶ X)
    (hf : ∀ j i, eComp SSet (pt j) (pt i) (tip n) ≫ f j =
      CartesianMonoidalCategory.snd _ _ ≫ f i) :
    ∃! g : subdivisionCollapseQuotient.obj ⦋n⦌ ⟶ X, ∀ i, toQuotient i ≫ g = f i := by
  have h (d : ℕ) : Compatible (n := n) (d := d)
      (fun i b ↦ (f i).app (op ⦋d⦌) b) := by
    intro j i a b
    let A := pt.{u} j ⟶[SSet.{u}] pt i
    let B := pt.{u} i ⟶[SSet.{u}] tip n
    exact congrArg (fun t : (MonoidalCategoryStruct.tensorObj A B) ⟶ X ↦
      t.app (op ⦋d⦌) (a, b)) (hf j i)
  let g := SubdivisionCollapseQuotient.desc (n := n) (suffix 0 ≫ f 0)
    (fun d _ _ _ e ↦ (h d).independent e)
  have hg (i : Fin (n + 1)) : toQuotient i ≫ g = f i := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro b
    exact (h d.unop.len).compute i b
  exact ⟨g, hg, fun k hk ↦ (cancel_epi (toQuotient 0)).mp ((hk 0).trans (hg 0).symm)⟩

open AugmentedSimplexCategory RightMappingComparison

variable (f : ⦋n⦌ ⟶ ⦋m⦌)

/-- Extend the simplex operator to the cone by the ordered sum with [0]. -/
abbrev coneMap : ⦋n + 1⦌ ⟶ ⦋m + 1⦌ := tensorHomOf f (𝟙 ⦋0⦌)

theorem coneMap_castSucc (i : Fin (n + 1)) :
    (coneMap f).toOrderHom i.castSucc = (f.toOrderHom i).castSucc := by
  have h : inl' ⦋n⦌ ⦋0⦌ ≫ coneMap f = f ≫ inl' ⦋m⦌ ⦋0⦌ :=
    inl_comp_tensorHom (x₁ := .of ⦋n⦌) (y₁ := .of ⦋m⦌)
      (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) f (𝟙 _)
  have e := congrArg (fun g : ⦋n⦌ ⟶ ⦋m + 1⦌ ↦ g.toOrderHom i) h
  change (coneMap f).toOrderHom ((inl' ⦋n⦌ ⦋0⦌).toOrderHom i) =
    (inl' ⦋m⦌ ⦋0⦌).toOrderHom (f.toOrderHom i) at e
  rw [inl'_eval, inl'_eval] at e
  exact e

theorem coneMap_last :
    (coneMap f).toOrderHom (Fin.last (n + 1)) = Fin.last (m + 1) := by
  have h : inr' ⦋n⦌ ⦋0⦌ ≫ coneMap f = 𝟙 ⦋0⦌ ≫ inr' ⦋m⦌ ⦋0⦌ :=
    inr_comp_tensorHom (x₁ := .of ⦋n⦌) (y₁ := .of ⦋m⦌)
      (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) f (𝟙 _)
  have e := congrArg (fun g : ⦋0⦌ ⟶ ⦋m + 1⦌ ↦ g.toOrderHom 0) h
  change (coneMap f).toOrderHom ((inr' ⦋n⦌ ⦋0⦌).toOrderHom 0) =
    (inr' ⦋m⦌ ⦋0⦌).toOrderHom 0 at e
  rw [inr'_eval, inr'_eval] at e
  exact e

/-- The enriched functor on thickenings induced by the extended simplex operator. -/
abbrev thickeningMap : EnrichedFunctor SSet.{u} (Thickening.{u} n) (Thickening.{u} m) :=
  SimplicialThickening.functor (coneMap f).toOrderHom.uliftMap

theorem thickeningMap_pt (i : Fin (n + 1)) :
    (thickeningMap.{u} f).obj (pt i) = pt (f.toOrderHom i) :=
  congrArg (fun t ↦ SimplicialThickening.mk (ULift.up t)) (coneMap_castSucc f i)

theorem thickeningMap_tip : (thickeningMap.{u} f).obj (tip n) = tip m :=
  congrArg (fun t ↦ SimplicialThickening.mk (ULift.up t)) (coneMap_last f)

/-- Apply the actual enriched Hom map with the specified endpoint transports. -/
def pathMap (i : Fin (n + 1)) :
    (pt.{u} i ⟶[SSet.{u}] tip n) ⟶ (pt (f.toOrderHom i) ⟶[SSet.{u}] tip m) :=
  homMap (A := EnrichedCat.of SSet.{u} (Thickening.{u} n))
    (B := EnrichedCat.of SSet.{u} (Thickening.{u} m))
    (thickeningMap f) (thickeningMap_pt f i) (thickeningMap_tip f)

private theorem homMap_image {a b : Thickening.{u} m}
    (ha : (thickeningMap f).obj (pt i) = a) (hb : (thickeningMap f).obj (tip n) = b)
    (x : (pt.{u} i ⟶[SSet.{u}] tip n) _⦋d⦌) (l : Fin (d + 1)) :
    (((homMap (A := EnrichedCat.of SSet.{u} (Thickening.{u} n))
      (B := EnrichedCat.of SSet.{u} (Thickening.{u} m))
      (thickeningMap f) ha hb).app (op ⦋d⦌) x).obj l).I =
        (coneMap f).toOrderHom.uliftMap '' (x.obj l).I := by
  subst a b
  rfl

/-- Deleting the final vertex commutes with direct image, also for
noninjective simplex operators. -/
theorem chain_naturality (i : Fin (n + 1)) :
    pathMap.{u} f i ≫ chain (f.toOrderHom i) = chain i ≫ SimplexCategory.sd.map f := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun l ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  apply NonemptyFiniteChains.ext
  ext ⟨k⟩
  change ULift.up k ∈ (pathPrefix (((pathMap f i).app d x).obj l)).finset ↔
    ULift.up k ∈ ((pathPrefix (x.obj l)).map f.toOrderHom.uliftMap).finset
  refine (mem_prefix (((pathMap f i).app d x).obj l) k).trans (Iff.trans ?_
    (NonemptyFiniteChains.mem_map_iff _ _ _).symm)
  have image : (((pathMap f i).app d x).obj l).I =
      (coneMap f).toOrderHom.uliftMap '' (x.obj l).I :=
    homMap_image f (thickeningMap_pt f i) (thickeningMap_tip f) x l
  rw [image]
  constructor
  · rintro ⟨⟨t⟩, ht, e⟩
    have e' : (coneMap f).toOrderHom t = k.castSucc := congrArg ULift.down e
    cases t using Fin.lastCases with
    | last =>
      rw [coneMap_last] at e'
      exact (Fin.castSucc_ne_last k e'.symm).elim
    | cast t =>
      rw [coneMap_castSucc] at e'
      exact ⟨ULift.up t, (mem_prefix _ _).mpr ht, congrArg ULift.up (Fin.castSucc_injective _ e')⟩
  · rintro ⟨⟨t⟩, ht, e⟩
    have e' : f.toOrderHom t = k := congrArg ULift.down e
    exact ⟨ULift.up t.castSucc, (mem_prefix _ _).mp ht,
      congrArg ULift.up ((coneMap_castSucc f t).trans (congrArg Fin.castSucc e'))⟩

/-- Naturality of the mixed path presentation of the quotient. -/
theorem toQuotient_naturality (i : Fin (n + 1)) :
    pathMap.{u} f i ≫ toQuotient (f.toOrderHom i) =
      toQuotient i ≫ subdivisionCollapseQuotient.map f := by
  rw [toQuotient, toQuotient, ← Category.assoc, chain_naturality,
    Category.assoc, Category.assoc, subdivisionCollapseQuotientMap.naturality]

end
end LeanFormalizations.Quasicategories.MixedPathQuotient
