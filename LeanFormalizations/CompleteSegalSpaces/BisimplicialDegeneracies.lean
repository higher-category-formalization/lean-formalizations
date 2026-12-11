module

public import LeanFormalizations.CompleteSegalSpaces.Basic
public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveVerticalNaturality
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting

/-!
# Degeneracy decomposition for bisimplicial sets

Every bisimplex has a unique expression as two degeneracies applied
to a simplex nondegenerate in both directions. Applying the
simplicial Eilenberg–Zilber lemma twice gives existence. A vertical
degeneracy is split monic on each horizontal column, so it reflects
horizontal nondegeneracy and the two uniqueness arguments apply in
order. This supplies the attaching cells for bisimplicial lifting
arguments in the complete Segal space model.
-/

@[expose] public section

open CategoryTheory Functor Limits Opposite
open scoped Simplicial

universe u
namespace LeanFormalizations.CompleteSegalSpaces

/-- The simplices of a simplicial space in horizontal and vertical bidegree. -/
abbrev BiSimplex (X : BisimplicialSet.{u}) (m n : ℕ) :=
  (X.obj (op ⦋m⦌)).obj (op ⦋n⦌)

/-- Nondegeneracy in both simplicial directions. -/
def IsBiNondegenerate (X : BisimplicialSet.{u}) {m n : ℕ} (x : BiSimplex X m n) : Prop :=
  x ∈ (horizontalColumn X (op ⦋n⦌)).nonDegenerate m ∧
    x ∈ (X.obj (op ⦋m⦌)).nonDegenerate n

set_option backward.isDefEq.respectTransparency false in
/-- Decompose a bisimplex first horizontally and then vertically. -/
theorem exists_biNondegenerate (X : BisimplicialSet.{u}) {m n : ℕ} (x : BiSimplex X m n) :
    ∃ (p q : ℕ) (h : ⦋m⦌ ⟶ ⦋p⦌) (v : ⦋n⦌ ⟶ ⦋q⦌) (_ : Epi h) (_ : Epi v)
      (y : BiSimplex X p q), IsBiNondegenerate X y ∧
      x = (X.map h.op).app (op ⦋n⦌) ((X.obj (op ⦋p⦌)).map v.op y) := by
  obtain ⟨p, h, hh, a, ha⟩ := (horizontalColumn X (op ⦋n⦌)).exists_nonDegenerate x
  obtain ⟨q, v, hv, b, hb⟩ := (X.obj (op ⦋p⦌)).exists_nonDegenerate a.1
  refine ⟨p, q, h, v, hh, hv, b.1, ⟨?_, b.2⟩, ?_⟩
  · apply SSet.nonDegenerate_of_app_apply ((horizontalColumnFunctors.map v.op).app X)
    change (X.obj (op ⦋p⦌)).map v.op b.1 ∈ (horizontalColumn X (op ⦋n⦌)).nonDegenerate p
    rw [← hb]
    exact a.2
  · change x = (horizontalColumn X (op ⦋n⦌)).map h.op ((X.obj (op ⦋p⦌)).map v.op b.1)
    rw [← hb]
    exact ha

/-- Two degeneracies with a common simplex nondegenerate in both directions. -/
structure BiDegeneracy (X : BisimplicialSet.{u}) (m n : ℕ) where
  horizontalDegree : ℕ
  verticalDegree : ℕ
  horizontal : ⦋m⦌ ⟶ ⦋horizontalDegree⦌
  vertical : ⦋n⦌ ⟶ ⦋verticalDegree⦌
  horizontalEpi : Epi horizontal
  verticalEpi : Epi vertical
  simplex : BiSimplex X horizontalDegree verticalDegree
  nondegenerate : IsBiNondegenerate X simplex

attribute [instance] BiDegeneracy.horizontalEpi BiDegeneracy.verticalEpi

set_option backward.isDefEq.respectTransparency false in
/-- Applying the vertical degeneracy retains horizontal nondegeneracy. -/
def BiDegeneracy.horizontalNondegenerate {X : BisimplicialSet.{u}} {m n : ℕ}
    (d : BiDegeneracy X m n) : (horizontalColumn X (op ⦋n⦌)).nonDegenerate d.horizontalDegree := by
  let F : SimplexCategoryᵒᵖ ⥤ SSet.{u} := horizontalColumnFunctors ⋙
    (evaluation (SimplicialObject SSet.{u}) SSet.{u}).obj X
  let : IsSplitEpi d.vertical := isSplitEpi_of_epi d.vertical
  exact ⟨((X.obj (op ⦋d.horizontalDegree⦌)).map d.vertical.op) d.simplex,
    (SSet.nonDegenerate_iff_of_mono (F.map d.vertical.op) d.simplex).2 d.nondegenerate.1⟩

/-- Evaluation of the two degeneracies in the indicated bidegree. -/
def BiDegeneracy.expand {X : BisimplicialSet.{u}} {m n : ℕ}
    (d : BiDegeneracy X m n) : BiSimplex X m n :=
  (X.map d.horizontal.op).app (op ⦋n⦌) ((X.obj (op ⦋d.horizontalDegree⦌)).map d.vertical.op d.simplex)

set_option backward.isDefEq.respectTransparency false in
/-- The two degeneracy operators and their bi-nondegenerate simplex are unique. -/
theorem BiDegeneracy.expand_bijective (X : BisimplicialSet.{u}) (m n : ℕ) :
    Function.Bijective (BiDegeneracy.expand (X := X) (m := m) (n := n)) := by
  constructor
  · intro a b eq
    have ha : a.expand = (horizontalColumn X (op ⦋n⦌)).map a.horizontal.op a.horizontalNondegenerate := rfl
    have hb : a.expand = (horizontalColumn X (op ⦋n⦌)).map b.horizontal.op b.horizontalNondegenerate :=
      eq
    have hd := (horizontalColumn X (op ⦋n⦌)).unique_nonDegenerate_dim
      a.expand a.horizontal a.horizontalNondegenerate ha b.horizontal b.horizontalNondegenerate hb
    cases a with
    | mk p q h v hep vep x hx =>
      cases b with
      | mk p' q' h' v' hep' vep' x' hx' =>
        dsimp only at hd
        subst p'
        let a : BiDegeneracy X m n := ⟨p, q, h, v, hep, vep, x, hx⟩
        let b : BiDegeneracy X m n := ⟨p, q', h', v', hep', vep', x', hx'⟩
        have he : h = h' := (horizontalColumn X (op ⦋n⦌)).unique_nonDegenerate_map
          a.expand h a.horizontalNondegenerate ha h' b.horizontalNondegenerate hb
        have hm := (horizontalColumn X (op ⦋n⦌)).unique_nonDegenerate_simplex
          a.expand h a.horizontalNondegenerate ha h' b.horizontalNondegenerate hb
        have er : (X.obj (op ⦋p⦌)).map v.op x = (X.obj (op ⦋p⦌)).map v'.op x' :=
          congrArg Subtype.val hm
        let R := X.obj (op ⦋p⦌)
        have ve := R.unique_nonDegenerate_dim _ v ⟨x, hx.2⟩ rfl v' ⟨x', hx'.2⟩ er
        subst q'
        have ee : v = v' := R.unique_nonDegenerate_map _ v ⟨x, hx.2⟩ rfl v' ⟨x', hx'.2⟩ er
        have se : x = x' := congrArg Subtype.val
          (R.unique_nonDegenerate_simplex _ v ⟨x, hx.2⟩ rfl v' ⟨x', hx'.2⟩ er)
        subst h'
        subst v'
        subst x'
        rfl
  · intro x
    obtain ⟨p, q, h, v, hh, hv, y, hy, rfl⟩ := exists_biNondegenerate X x
    exact ⟨⟨p, q, h, v, hh, hv, y, hy⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Bisimplicial monomorphisms preserve and reflect nondegeneracy in both directions. -/
theorem isBiNondegenerate_iff_of_mono {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) [Mono f]
    {m n : ℕ} (x : BiSimplex X m n) :
    IsBiNondegenerate Y ((f.app (op ⦋m⦌)).app (op ⦋n⦌) x) ↔ IsBiNondegenerate X x := by
  let c := (horizontalColumnFunctors.obj (op ⦋n⦌)).map f
  let monoRows := (NatTrans.mono_iff_mono_app f).1 (inferInstance : Mono f)
  let : Mono (f.app (op ⦋m⦌)) := monoRows _
  let : Mono c := by
    apply (NatTrans.mono_iff_mono_app c).2
    intro k
    let : Mono (f.app k) := monoRows k
    exact (NatTrans.mono_iff_mono_app (f.app k)).1 inferInstance (op ⦋n⦌)
  exact (SSet.nonDegenerate_iff_of_mono c x).and
    (SSet.nonDegenerate_iff_of_mono (f.app (op ⦋m⦌)) x)

-- In the exterior product of two walking arrows, different
-- degeneracies in the two axes recover their common nondegenerate square.
set_option backward.isDefEq.respectTransparency false in
example :
    let K := (Δ[1] : SSet.{0})
    let X := (simplicialSpaceExternalProduct.obj K).obj K
    let h := SimplexCategory.σ (n := 1) (0 : Fin 2)
    let v := SimplexCategory.σ (n := 1) (1 : Fin 2)
    ∃ d : BiDegeneracy X 2 2,
      d.horizontalDegree = 1 ∧ d.verticalDegree = 1 ∧
      d.expand = (SSet.stdSimplex.objEquiv.symm h, SSet.stdSimplex.objEquiv.symm v) ∧
      ∀ d', d'.expand = d.expand → d' = d := by
  intro K X h v
  let id1 : K.obj (op ⦋1⦌) := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let fst : horizontalColumn X (op ⦋1⦌) ⟶ K :=
    { app m := ↾Prod.fst
      naturality _ _ _ := rfl }
  let snd : X.obj (op ⦋1⦌) ⟶ K :=
    { app n := ↾Prod.snd
      naturality _ _ _ := rfl }
  have hId : id1 ∈ K.nonDegenerate 1 := SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1
  let d : BiDegeneracy X 2 2 :=
    ⟨1, 1, h, v, inferInstance, inferInstance, (id1, id1),
      ⟨SSet.nonDegenerate_of_app_apply fst hId, SSet.nonDegenerate_of_app_apply snd hId⟩⟩
  refine ⟨d, rfl, rfl, ?_, fun _ eq ↦ (BiDegeneracy.expand_bijective X 2 2).1 eq⟩
  change (K.map h.op id1, K.map v.op id1) = _
  apply Prod.ext
  · change K.map h.op id1 = SSet.stdSimplex.objEquiv.symm h
    rw [SSet.stdSimplex.map_objEquiv_symm]
    change SSet.stdSimplex.objEquiv.symm (h ≫ 𝟙 _) = _
    rw [Category.comp_id]
  · change K.map v.op id1 = SSet.stdSimplex.objEquiv.symm v
    rw [SSet.stdSimplex.map_objEquiv_symm]
    change SSet.stdSimplex.objEquiv.symm (v ≫ 𝟙 _) = _
    rw [Category.comp_id]

end LeanFormalizations.CompleteSegalSpaces
