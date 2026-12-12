module

public import LeanFormalizations.Quasicategories.SubdivisionLastVertex

/-!
# The quotient of subdivision by elementary collapses

The [quotient description in HTT §2.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L261-L283)
collapses the face with coordinate i equal to one by forgetting the
coordinates below i. In each bidegree a single such identification
suffices for equality in the quotient. This yields a cosimplicial
simplicial set and the [projection induced by the maximum map](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L303-L309).

Identifying this model with the coherent Hom of the collapsed cone
remains a separate step.
-/

@[expose] public section

open CategoryTheory Opposite PartialOrder SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {n d : ℕ} {i j : Fin (n + 1)}
  {x y z : (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌}

/-- An element of the first set lies in all the sets of a chain. -/
theorem SubdivisionCollapse.exists_refl (x : (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌) :
    ∃ i, SubdivisionCollapse i x x := by
  obtain ⟨⟨i⟩, hi⟩ := (x.obj 0).nonempty
  refine ⟨i, fun k ↦ ?_⟩
  have h : x.obj 0 ≤ x.obj k := (x.map (homOfLE (Fin.zero_le k))).le
  have hk := (NonemptyFiniteChains.le_iff _ _).mp h hi
  exact ⟨hk, hk, fun _ _ ↦ Iff.rfl⟩

theorem SubdivisionCollapse.symm (h : SubdivisionCollapse i x y) : SubdivisionCollapse i y x :=
  fun l ↦ ⟨(h l).2.1, (h l).1, fun k hk ↦ ((h l).2.2 k hk).symm⟩

/-- The larger coordinate is common to the two outer chains. If i < j,
the first pair agrees at j, and if j < i, the second pair agrees at i. -/
theorem SubdivisionCollapse.trans (h : SubdivisionCollapse i x y) (g : SubdivisionCollapse j y z) :
    SubdivisionCollapse (max i j) x z := by
  intro l
  obtain ⟨hxi, hyi, hxy⟩ := h l
  obtain ⟨hyj, hzj, hyz⟩ := g l
  refine ⟨?_, ?_, fun k hk ↦ (hxy k (max_lt_iff.mp hk).1).trans (hyz k (max_lt_iff.mp hk).2)⟩
  · rcases le_or_gt j i with hji | hij
    · rwa [max_eq_left hji]
    · rw [max_eq_right hij.le]
      exact (hxy j hij).mpr hyj
  · rcases le_or_gt i j with hij | hji
    · rwa [max_eq_right hij]
    · rw [max_eq_left hji.le]
      exact (hyz i hji).mp hyi

/-- The elementary identifications already give an equivalence relation. -/
def subdivisionCollapseSetoid (n d : ℕ) : Setoid ((SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌) where
  r x y := ∃ i, SubdivisionCollapse i x y
  iseqv := ⟨SubdivisionCollapse.exists_refl,
    fun ⟨i, h⟩ ↦ ⟨i, h.symm⟩,
    fun ⟨i, h⟩ ⟨j, g⟩ ↦ ⟨max i j, h.trans g⟩⟩

namespace SubdivisionCollapseQuotient

/-- The quotient for a fixed ordinal, with simplicial operators given by restriction. -/
def obj (n : ℕ) : SSet.{u} where
  obj d := _root_.Quotient (subdivisionCollapseSetoid.{u} n d.unop.len)
  map {d e} g := TypeCat.ofHom <|
    Quotient.map ((SimplexCategory.sd.{u}.obj ⦋n⦌).map g) (by
      rintro x y ⟨i, h⟩
      exact ⟨i, h.restrict g.unop⟩)
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro q
    refine Quotient.inductionOn q (fun x ↦ ?_)
    change Quotient.mk (subdivisionCollapseSetoid.{u} n d.unop.len)
      ((SimplexCategory.sd.obj ⦋n⦌).map (𝟙 d) x) = Quotient.mk _ x
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp {d e f} g h := by
    apply ConcreteCategory.hom_ext
    intro q
    refine Quotient.inductionOn q (fun x ↦ ?_)
    change Quotient.mk (subdivisionCollapseSetoid.{u} n f.unop.len)
      ((SimplexCategory.sd.obj ⦋n⦌).map (g ≫ h) x) = Quotient.mk _
        ((SimplexCategory.sd.obj ⦋n⦌).map h ((SimplexCategory.sd.obj ⦋n⦌).map g x))
    rw [CategoryTheory.Functor.map_comp]
    rfl

/-- Send each chain to its class. -/
def mk (n : ℕ) : SimplexCategory.sd.{u}.obj ⦋n⦌ ⟶ obj n where
  app d := TypeCat.ofHom (Quotient.mk (subdivisionCollapseSetoid.{u} n d.unop.len))
  naturality _ _ _ := rfl

/-- Two chains have equal classes exactly when one choice of coordinate
works at every vertex. -/
theorem mk_eq_iff : (mk n).app (op ⦋d⦌) x = (mk n).app (op ⦋d⦌) y ↔
    ∃ i, SubdivisionCollapse i x y :=
  Quotient.eq (r := subdivisionCollapseSetoid.{u} n d) (x := x) (y := y)

instance (n : ℕ) : Epi (mk.{u} n) := by
  have (d : SimplexCategoryᵒᵖ) : Epi ((mk.{u} n).app d) :=
    (epi_iff_surjective _).mpr (Quotient.mk_surjective (s := subdivisionCollapseSetoid.{u} n d.unop.len))
  exact NatTrans.epi_of_epi_app _

variable {X : SSet.{u}} (f : SimplexCategory.sd.obj ⦋n⦌ ⟶ X)
  (hf : ∀ ⦃d : ℕ⦄ ⦃i : Fin (n + 1)⦄ ⦃x y : (SimplexCategory.sd.obj ⦋n⦌) _⦋d⦌⦄,
    SubdivisionCollapse i x y → f.app (op ⦋d⦌) x = f.app (op ⦋d⦌) y)

/-- Descend a simplicial map that respects each elementary collapse.
The factorization is unique since `mk n` is epi. -/
def desc : obj n ⟶ X where
  app d := TypeCat.ofHom <| Quotient.lift (f.app d) (by
    rintro x y ⟨i, h⟩
    exact hf h)
  naturality d e g := by
    apply ConcreteCategory.hom_ext
    intro q
    exact Quotient.inductionOn q (fun x ↦ f.naturality_apply g x)

@[reassoc (attr := simp)]
theorem mk_desc : mk n ≫ desc f hf = f := rfl

/-- The map of quotients induced by direct image along an arbitrary simplex operator. -/
def map {n m : SimplexCategory} (g : n ⟶ m) : obj.{u} n.len ⟶ obj m.len :=
  desc (SimplexCategory.sd.map g ≫ mk m.len) (by
    intro d i x y h
    exact mk_eq_iff.mpr ⟨g.toOrderHom i, h.map g⟩)

@[reassoc (attr := simp)]
theorem mk_map {n m : SimplexCategory} (g : n ⟶ m) :
    mk.{u} n.len ≫ map g = SimplexCategory.sd.map g ≫ mk m.len := rfl

end SubdivisionCollapseQuotient

open SubdivisionCollapseQuotient

/-- The cosimplicial quotient of the subdivisions of the standard simplices. -/
def subdivisionCollapseQuotient : CosimplicialObject SSet.{u} where
  obj n := SubdivisionCollapseQuotient.obj n.len
  map g := SubdivisionCollapseQuotient.map g
  map_id n := by
    rw [← cancel_epi (mk n.len), mk_map, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  map_comp {n m l} f g := by
    rw [← cancel_epi (mk n.len), mk_map, CategoryTheory.Functor.map_comp,
      mk_map_assoc, Category.assoc, mk_map]

/-- The quotient projection in both variables. -/
def subdivisionCollapseQuotientMap : SimplexCategory.sd.{u} ⟶ subdivisionCollapseQuotient where
  app n := mk n.len
  naturality _ _ g := (mk_map g).symm

instance : Epi subdivisionCollapseQuotientMap.{u} := by
  have (n : SimplexCategory) : Epi (subdivisionCollapseQuotientMap.{u}.app n) :=
    inferInstanceAs (Epi (mk.{u} n.len))
  exact NatTrans.epi_of_epi_app _

section

variable {D : CosimplicialObject SSet.{u}} (φ : SimplexCategory.sd ⟶ D)
  (hφ : ∀ ⦃n d : ℕ⦄ ⦃i : Fin (n + 1)⦄ ⦃x y : (SimplexCategory.sd.obj ⦋n⦌) _⦋d⦌⦄,
    SubdivisionCollapse i x y → (φ.app ⦋n⦌).app (op ⦋d⦌) x = (φ.app ⦋n⦌).app (op ⦋d⦌) y)

/-- Descend a cosimplicial map that respects the elementary collapses.
The factorization is unique since `subdivisionCollapseQuotientMap` is epi. -/
def subdivisionCollapseDesc : subdivisionCollapseQuotient ⟶ D where
  app n := desc (φ.app n) (hφ (n := n.len))
  naturality n m g := by
    change SubdivisionCollapseQuotient.map g ≫ desc (φ.app m) _ =
      desc (φ.app n) _ ≫ D.map g
    rw [← cancel_epi (mk n.len), mk_map_assoc, mk_desc, mk_desc_assoc, φ.naturality]

@[reassoc (attr := simp)]
theorem subdivisionCollapseQuotientMap_desc :
    subdivisionCollapseQuotientMap ≫ subdivisionCollapseDesc φ hφ = φ := rfl

end

/-- The maximum map on the quotient model. -/
def subdivisionQuotientProjection : subdivisionCollapseQuotient.{u} ⟶ SSet.stdSimplex :=
  subdivisionCollapseDesc subdivisionLastVertex (fun _ _ _ _ _ h ↦ h.lastVertex_eq)

@[reassoc (attr := simp)]
theorem subdivisionCollapseQuotientMap_projection :
    subdivisionCollapseQuotientMap.{u} ≫ subdivisionQuotientProjection = subdivisionLastVertex := rfl

end

end LeanFormalizations.Quasicategories
