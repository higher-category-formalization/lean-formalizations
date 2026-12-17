module

public import LeanFormalizations.Quasicategories.JoinWithTerminal
public import LeanFormalizations.Quasicategories.NerveJoin
public import LeanFormalizations.Quasicategories.PosetNerveSubsets
public import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.IsoCat

/-!
# The right cone on the proper subsets of an ordinal

[Jardine, *Simplicial approximation*, Lemma 4.1](https://www2.math.ethz.ch/EMIS/journals/TAC/volumes/12/2/12-02.pdf#page=12)
identifies the nerve of a poset with a freely adjoined greatest element as
a right simplicial cone. For the subdivision of a simplex the cone vertex
is the full set of ordinal vertices. The base consists of flags of proper
subsets, which omit a common vertex since their last subset contains the rest.
-/

@[expose] public section

open CategoryTheory Opposite PartialOrder SSet
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable (P : Type u) [PartialOrder P] [OrderTop P]

local notation "P₀" => {p : P // p ≠ ⊤}

private def includeProper : P₀ ⥤ P :=
  (show Monotone (Subtype.val : P₀ → P) from fun _ _ h ↦ h).functor

private def sendStarToTop : WithTerminal P₀ ⥤ P :=
  WithTerminal.lift (Z := ⊤) (includeProper P) (fun _ ↦ homOfLE le_top)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

private instance : (sendStarToTop P).IsIso where
  faithful := ⟨by
    rintro (x | _) (y | _) f g _
    · exact Subsingleton.elim (α := x ⟶ y) f g
    · exact Subsingleton.elim (α := PUnit) f g
    · exact (WithTerminal.false_of_from_star f).elim
    · exact Subsingleton.elim (α := PUnit) f g⟩
  full := ⟨by
    rintro (x | _) (y | _) f
    · exact ⟨(homOfLE (leOfHom f) : x ⟶ y), Subsingleton.elim _ _⟩
    · exact ⟨WithTerminal.homFrom x, Subsingleton.elim _ _⟩
    · exact (y.property (top_le_iff.mp (leOfHom f))).elim
    · exact ⟨𝟙 _, Subsingleton.elim _ _⟩⟩
  bijective_obj := by
    constructor
    · rintro (x | _) (y | _) h
      · exact congrArg WithTerminal.of (Subtype.ext h)
      · exact (x.property h).elim
      · exact (y.property h.symm).elim
      · rfl
    · intro x
      by_cases h : x = ⊤
      · exact ⟨WithTerminal.star, h.symm⟩
      · exact ⟨WithTerminal.of ⟨x, h⟩, rfl⟩

private def joinWithTop : P₀ ⋆ (ULift.{u} (Fin 1)) ⥤ P :=
  JoinWithTerminal.collapse P₀ (ULift.{u} (Fin 1)) ⋙ sendStarToTop P

private def joinWithTopIso : IsoCat (P₀ ⋆ (ULift.{u} (Fin 1))) P :=
  (show IsoCat (P₀ ⋆ (ULift.{u} (Fin 1))) (WithTerminal P₀) from
    { functor := JoinWithTerminal.collapse P₀ (ULift.{u} (Fin 1))
      inverse := JoinWithTerminal.insert P₀ (ULift.up (0 : Fin 1))
      unit_eq := (JoinWithTerminal.collapse_insert P₀ (ULift.up (0 : Fin 1))).symm
      counit_eq := JoinWithTerminal.insert_collapse P₀ (ULift.up (0 : Fin 1)) }).trans
    (sendStarToTop P).asIsomorphism

private def joinWithTopNerveIso : nerve (P₀ ⋆ (ULift.{u} (Fin 1))) ≅ nerve P where
  hom := nerveMap (joinWithTop P)
  inv := nerveMap (joinWithTopIso P).inverse
  hom_inv_id := by
    change nerveMap ((joinWithTopIso P).functor ⋙ (joinWithTopIso P).inverse) = _
    rw [← (joinWithTopIso P).unit_eq]
    rfl
  inv_hom_id := by
    change nerveMap ((joinWithTopIso P).inverse ⋙ (joinWithTopIso P).functor) = _
    rw [(joinWithTopIso P).counit_eq]
    rfl

/-- The nerve of a poset with a greatest element is the right simplicial cone
on the nerve of the full subposet of the other elements. -/
@[no_expose]
def posetNerveRightConeIso : simplicialJoin (nerve P₀) (Δ[0] : SSet.{u}) ≅ nerve P :=
  simplicialJoinBifunctor.mapIso ((Iso.refl (nerve P₀)).prod (stdSimplex.isoNerve 0)) ≪≫
    (nerveJoinIso P₀ (ULift.{u} (Fin 1))).symm ≪≫ joinWithTopNerveIso P

/-- The base summand is the inclusion of the full subposet. -/
theorem posetNerveRightConeIso_inl :
    simplicialJoinInl (nerve P₀) Δ[0] ≫ (posetNerveRightConeIso P).hom =
      nerveSubsetInclusion {p : P | p ≠ ⊤} := by
  change _ ≫ (simplicialJoinBifunctor.map (𝟙 (nerve P₀) ×ₘ (stdSimplex.isoNerve 0).hom) ≫
    ((nerveJoinIso P₀ (ULift.{u} (Fin 1))).inv ≫ nerveMap (joinWithTop P))) = _
  simp only [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, nerveJoinIso_inl]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  rw [nerveSubsetInclusion_app_obj]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The right summand is the vertex of the greatest element. -/
theorem posetNerveRightConeIso_inr :
    simplicialJoinInr (nerve P₀) Δ[0] ≫ (posetNerveRightConeIso P).hom =
      SSet.const (ComposableArrows.mk₀ (⊤ : P)) := by
  change _ ≫ (simplicialJoinBifunctor.map (𝟙 (nerve P₀) ×ₘ (stdSimplex.isoNerve 0).hom) ≫
    ((nerveJoinIso P₀ (ULift.{u} (Fin 1))).inv ≫ nerveMap (joinWithTop P))) = _
  rw [← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    Category.assoc, reassoc_of% (nerveJoinIso_inr P₀ (ULift.{u} (Fin 1)))]
  apply (SSet.yonedaEquiv (X := nerve P)).injective
  rw [SSet.yonedaEquiv_const]
  exact ComposableArrows.ext₀ rfl

/-- The full ordinal subset, which gives the cone vertex in its subdivision. -/
def subdivisionFullSet (n : ℕ) : NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) where
  finset := Finset.univ
  comparable a b := le_total a.val b.val

local instance (n : ℕ) : OrderTop (NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) where
  top := subdivisionFullSet n
  le_top _ := Finset.subset_univ _

/-- The poset of nonempty proper subsets of the vertices of `Δ[n]`. -/
abbrev SubdivisionProperSubsets (n : ℕ) :=
  {s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) // s ≠ subdivisionFullSet n}

/-- Include the base nerve of proper subsets into the actual subdivided simplex. -/
def subdivisionRightConeBase (n : ℕ) :
    nerve (SubdivisionProperSubsets.{u} n) ⟶ sd.obj (Δ[n] : SSet.{u}) :=
  nerveSubsetInclusion
      {s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) | s ≠ subdivisionFullSet n} ≫
    (stdSimplex.sdIso.app ⦋n⦌).inv

set_option backward.isDefEq.respectTransparency false in
instance (n : ℕ) : Mono (subdivisionRightConeBase.{u} n) := by
  exact mono_comp
    (nerveSubsetInclusion {s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) |
      s ≠ subdivisionFullSet n}) (stdSimplex.sdIso.app ⦋n⦌).inv

/-- Barycentric subdivision makes the simplex a right cone on the proper subset nerve. -/
@[no_expose]
def subdivisionRightConeIso (n : ℕ) :
    simplicialJoin (nerve (SubdivisionProperSubsets.{u} n)) Δ[0] ≅
      sd.obj (Δ[n] : SSet.{u}) :=
  posetNerveRightConeIso (NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) ≪≫
    (stdSimplex.sdIso.app ⦋n⦌).symm

set_option backward.isDefEq.respectTransparency false in
/-- The left summand includes the proper subset nerve into the subdivided simplex. -/
theorem subdivisionRightConeIso_inl (n : ℕ) :
    simplicialJoinInl (nerve (SubdivisionProperSubsets.{u} n)) Δ[0] ≫
      (subdivisionRightConeIso n).hom = subdivisionRightConeBase n := by
  change _ ≫ ((posetNerveRightConeIso (NonemptyFiniteChains (ULift.{u} (Fin (n + 1))))).hom ≫
    (stdSimplex.sdIso.app ⦋n⦌).inv) = _
  rw [← Category.assoc]
  exact congrArg (fun f ↦ f ≫ (stdSimplex.sdIso.app ⦋n⦌).inv)
    (posetNerveRightConeIso_inl (NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))))

set_option backward.isDefEq.respectTransparency false in
/-- The cone vertex, in the simplex subdivision, is the full set of vertices. -/
theorem subdivisionRightConeIso_inr (n : ℕ) :
    simplicialJoinInr (nerve (SubdivisionProperSubsets.{u} n)) Δ[0] ≫
      (subdivisionRightConeIso n).hom =
      SSet.const (ComposableArrows.mk₀ (subdivisionFullSet n)) ≫
        (stdSimplex.sdIso.app ⦋n⦌).inv := by
  change _ ≫ ((posetNerveRightConeIso (NonemptyFiniteChains (ULift.{u} (Fin (n + 1))))).hom ≫
    (stdSimplex.sdIso.app ⦋n⦌).inv) = _
  rw [← Category.assoc]
  exact congrArg (fun f ↦ f ≫ (stdSimplex.sdIso.app ⦋n⦌).inv)
    (posetNerveRightConeIso_inr (NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))))

set_option backward.isDefEq.respectTransparency false in
/-- A simplex lies in the cone base precisely when the last subset of
its flag is proper. -/
theorem mem_range_subdivisionRightConeBase_iff_last {n d : ℕ}
    (x : (sd.obj (Δ[n] : SSet.{u})) _⦋d⦌) :
    x ∈ (Subcomplex.range (subdivisionRightConeBase n)).obj (op ⦋d⦌) ↔
      ((stdSimplex.sdIso.app ⦋n⦌).hom.app (op ⦋d⦌) x).obj (Fin.last d) ≠
        subdivisionFullSet n := by
  let e := stdSimplex.sdIso.{u}.app ⦋n⦌
  let flag := e.hom.app (op ⦋d⦌) x
  let incl := nerveSubsetInclusion
    {s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) | s ≠ subdivisionFullSet n}
  have hback (z : (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌) :
      e.hom.app (op ⦋d⦌) (e.inv.app (op ⦋d⦌) z) = z := by
    simp only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.inv_hom_id,
      NatTrans.id_app, ConcreteCategory.id_apply]
  change (∃ y, e.inv.app (op ⦋d⦌) (incl.app (op ⦋d⦌) y) = x) ↔ _
  constructor
  · rintro ⟨y, hy⟩
    have h : incl.app (op ⦋d⦌) y = flag :=
      (hback _).symm.trans (congrArg (e.hom.app (op ⦋d⦌)) hy)
    change flag.obj (Fin.last d) ≠ _
    rw [← h]
    exact (nerveSubsetInclusion_app_obj _ y (Fin.last d)).symm ▸ (y.obj (Fin.last d)).property
  · intro h
    have hproper (j : Fin (d + 1)) : flag.obj j ≠ subdivisionFullSet n := by
      intro he
      have hj : flag.obj j ≤ flag.obj (Fin.last d) :=
        leOfHom (flag.map (homOfLE (Fin.le_last j)))
      have ht : (⊤ : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) ≤ flag.obj (Fin.last d) := by
        change subdivisionFullSet n ≤ flag.obj (Fin.last d)
        exact he ▸ hj
      exact h (top_le_iff.mp ht)
    let vert (j : Fin (d + 1)) : SubdivisionProperSubsets.{u} n :=
      ⟨flag.obj j, hproper j⟩
    let y : ComposableArrows (SubdivisionProperSubsets.{u} n) d :=
      (show Monotone vert from fun _ _ h ↦ leOfHom (flag.map (homOfLE h))).functor
    have hy : incl.app (op ⦋d⦌) y = flag :=
      ComposableArrows.ext (fun i ↦ nerveSubsetInclusion_app_obj
        {s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) | s ≠ subdivisionFullSet n}
        (d := op ⦋d⦌) y i) (fun _ _ ↦ Subsingleton.elim _ _)
    refine ⟨y, ?_⟩
    rw [hy]
    simp only [flag, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id,
      NatTrans.id_app, ConcreteCategory.id_apply]

/-- A flag in the subdivided simplex lies in the cone base precisely when its
subsets omit a common vertex of the ordinal. -/
theorem mem_range_subdivisionRightConeBase_iff {n d : ℕ}
    (x : (sd.obj (Δ[n] : SSet.{u})) _⦋d⦌) :
    x ∈ (Subcomplex.range (subdivisionRightConeBase n)).obj (op ⦋d⦌) ↔
      ∃ i : Fin (n + 1), ∀ j : Fin (d + 1),
        ULift.up i ∉ (((stdSimplex.sdIso.app ⦋n⦌).hom.app (op ⦋d⦌) x).obj j).finset := by
  classical
  rw [mem_range_subdivisionRightConeBase_iff_last]
  let flag : ComposableArrows (NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) d :=
    (stdSimplex.sdIso.app ⦋n⦌).hom.app (op ⦋d⦌) x
  constructor
  · intro h
    have hmissing : ∃ i : ULift.{u} (Fin (n + 1)), i ∉ (flag.obj (Fin.last d)).finset := by
      by_contra! hall
      have he : (flag.obj (Fin.last d)).finset = Finset.univ := Finset.eq_univ_of_forall hall
      exact h (NonemptyFiniteChains.ext he)
    obtain ⟨⟨i⟩, hi⟩ := hmissing
    refine ⟨i, fun j hj ↦ hi ?_⟩
    exact (leOfHom (flag.map (homOfLE (Fin.le_last j))) :
      flag.obj j ≤ flag.obj (Fin.last d)) hj
  · rintro ⟨i, hi⟩ h
    exact hi (Fin.last d) (h.symm ▸ Finset.mem_univ (ULift.up i))

end

end LeanFormalizations.Quasicategories
