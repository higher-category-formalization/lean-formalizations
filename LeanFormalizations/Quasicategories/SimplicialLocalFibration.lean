module

public import LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLifts
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# Lifting representatives of equivalences along a simplicial local fibration

For simplicial enrichment, [HTT A.3.2.7–10](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap0-appendix.tex#L3204-L3256)
compares lifting an isomorphism of the component category with lifting a specified vertex
representing it. The target object and the source of the lifted arrow are fixed on the nose.
In simplicial sets every component has a vertex representative, so this comparison does not
require the target homs themselves to be Kan. It does require the maps of homs to lift paths.
-/

public section

open CategoryTheory HomotopicalAlgebra EnrichedCategory SSet Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w v' w'

namespace LeanFormalizations.Quasicategories.SimplicialLocalFibration

open SimplicialComponents

private theorem liftFace {K L : SSet.{u}} (p : K ⟶ L) [Fibration p] (j : Fin 2)
    (x : K _⦋0⦌) (b : L _⦋1⦌) (h : p.app _ x = L.δ j b) :
    ∃ a : K _⦋1⦌, K.δ j a = x ∧ p.app _ a = b := by
  have hd : anodyneExtensions (stdSimplex.{u}.δ j) := by
    fin_cases j
    · exact rightAnodyneExtensions_le_anodyneExtensions _ rightAnodyneExtensions_terminalEndpoint
    · exact leftAnodyneExtensions_le_anodyneExtensions _ leftAnodyneExtensions_initialEndpoint
  let sq : CommSq (SSet.yonedaEquiv.symm x) (stdSimplex.δ j) p (SSet.yonedaEquiv.symm b) := ⟨by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h⟩
  have hp := (HomotopicalAlgebra.fibration_iff _).1 (inferInstance : Fibration p)
  obtain ⟨l⟩ := ((hd p hp).sq_hasLift sq).exists_lift
  refine ⟨SSet.yonedaEquiv l.l, ?_, ?_⟩
  · simpa only [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] using
      congrArg SSet.yonedaEquiv l.fac_left
  · simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using
      congrArg SSet.yonedaEquiv l.fac_right

/-- A class over the component of `b` has a representative over the specified vertex `b`.
Neither simplicial set has to be Kan. -/
theorem exists_vertex_over_of_mapπ₀_eq {K L : SSet.{u}} (p : K ⟶ L) [Fibration p]
    (c : π₀ K) (b : L _⦋0⦌) (h : mapπ₀ p c = π₀.mk b) :
    ∃ a : K _⦋0⦌, π₀.mk a = c ∧ p.app _ a = b := by
  obtain ⟨z, rfl⟩ := π₀.mk_surjective c
  let R (y : L _⦋0⦌) := ∃ a : K _⦋0⦌, π₀.mk a = π₀.mk z ∧ p.app _ a = y
  have along {x y : L _⦋0⦌} (e : Edge x y) : R x ↔ R y := by
    constructor
    · rintro ⟨a, ha, hx⟩
      obtain ⟨d, h₁, hd⟩ := liftFace p 1 a e.edge (hx.trans e.src_eq.symm)
      refine ⟨K.δ 0 d, (π₀.sound (Edge.mk' d)).symm.trans ((congrArg π₀.mk h₁).trans ha), ?_⟩
      exact (δ_naturality_apply p 0 d).trans ((congrArg (L.δ 0) hd).trans e.tgt_eq)
    · rintro ⟨a, ha, hy⟩
      obtain ⟨d, h₀, hd⟩ := liftFace p 0 a e.edge (hy.trans e.tgt_eq.symm)
      refine ⟨K.δ 1 d, (π₀.sound (Edge.mk' d)).trans ((congrArg π₀.mk h₀).trans ha), ?_⟩
      exact (δ_naturality_apply p 1 d).trans ((congrArg (L.δ 1) hd).trans e.src_eq)
  have path {x y : L _⦋0⦌} (e : Relation.EqvGen π₀Rel x y) : R x ↔ R y := by
    induction e with
    | rel _ _ h => exact along h.some
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (path ((π₀.mk_eq_mk_iff _ _).1 h)).mp ⟨z, rfl, rfl⟩

/-- An ordinary isomorphism with specified source lifts with its original target and map
(Cisinski, Definition 3.3.9; HTT A.3.2.7). -/
@[expose] def LiftsIsomorphisms {C : Type v} {D : Type w} [Category.{v'} C] [Category.{w'} D]
    (P : C ⥤ D) : Prop := ∀ (x : C) (y : D) (e : P.obj x ≅ y),
      ∃ (t : C) (a : x ≅ t), P.IsHomLift e.hom a.hom

variable {C : Type v} {D : Type w} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
  (P : EnrichedFunctor SSet.{u} C D)

/-- Lift the given equivalence vertex, not just its component, out of the given source. -/
@[expose] def LiftsEquivalenceVertices : Prop := ∀ (x : C) (y : D) (b : (P.obj x ⟶[SSet] y) _⦋0⦌),
  IsIso (homMk b) → ∃ (t : C) (h : P.obj t = y) (a : (x ⟶[SSet] t) _⦋0⦌),
    IsIso (homMk a) ∧ (h ▸ (P.map x t).app _ a : (P.obj x ⟶[SSet] y) _⦋0⦌) = b

/-- The two conditions of the simplicial local-fibration definition, using actual homs
and the functor of ordinary component categories. -/
@[expose] def IsLocalFibration : Prop :=
  (∀ x t : C, Fibration (P.map x t)) ∧ LiftsIsomorphisms (componentFunctor P)

/-- Correct a given lifted component arrow to a vertex with the prescribed image,
without changing the given arrow. In particular an invertible lift stays invertible. -/
theorem exists_representative_over (x t : C) [Fibration (P.map x t)]
    (a : of.{u} x ⟶ of.{u} t) (b : (P.obj x ⟶[SSet] P.obj t) _⦋0⦌)
    (h : (componentFunctor P).map a = homMk b) :
    ∃ g : (x ⟶[SSet] t) _⦋0⦌, homMk g = a ∧ (P.map x t).app _ g = b :=
  exists_vertex_over_of_mapπ₀_eq (P.map x t) (homEquiv x t a) b
    (congrArg (homEquiv (P.obj x) (P.obj t)) h)

/-- A strict lift of each equivalence vertex gives a lift of each component isomorphism.
This direction requires no fibration assumption. -/
theorem liftsIsomorphisms_of_liftsEquivalenceVertices (h : LiftsEquivalenceVertices P) :
    LiftsIsomorphisms (componentFunctor P) := by
  intro x y e
  obtain ⟨b, hb⟩ := homMk_surjective (P.obj x) (show D from y) e.hom
  have hi : IsIso (homMk b) := hb.symm ▸ inferInstanceAs (IsIso e.hom)
  obtain ⟨t, ht, a, ha, he⟩ := h x y b hi
  change (componentFunctor P).obj (of t) = y at ht
  subst y
  refine ⟨of t, @asIso _ _ _ _ _ ha, ?_⟩
  have eq : (componentFunctor P).map (homMk a) = e.hom :=
    (congrArg (homMk (x := P.obj x) (y := P.obj t)) he).trans hb
  rw [← eq]
  exact IsHomLift.map _ _

/-- For homwise Kan fibrations the isomorphism-lifting test on components detects
strict equivalence-vertex lifting, with the original source object. -/
theorem liftsIsomorphisms_iff (hP : ∀ x t : C, Fibration (P.map x t)) :
    LiftsIsomorphisms (componentFunctor P) ↔ LiftsEquivalenceVertices P := by
  refine ⟨?_, liftsIsomorphisms_of_liftsEquivalenceVertices P⟩
  intro h x y b hb
  obtain ⟨t, a, ha⟩ := h (of x) (of y) (@asIso _ _ _ _ _ hb)
  have ht : P.obj t = y := @IsHomLift.codomain_eq _ _ _ _ (componentFunctor P) _ _ _ _ _ _ ha
  subst y
  let := hP x (show C from t)
  have hm := @IsHomLift.eq_of_isHomLift _ _ _ _ (componentFunctor P) _ _ _ _ ha
  obtain ⟨g, hg, he⟩ := exists_representative_over P x t a.hom b hm.symm
  refine ⟨t, rfl, g, ?_, he⟩
  exact hg.symm ▸ inferInstanceAs (IsIso a.hom)

/-- Vertex formulation of the simplicial local-fibration condition. -/
theorem isLocalFibration_iff : IsLocalFibration P ↔
    (∀ x t : C, Fibration (P.map x t)) ∧ LiftsEquivalenceVertices P :=
  and_congr_right (liftsIsomorphisms_iff P)

open RightMappingComparison SimplicialCategoryGenerators
attribute [local instance] enrichedFunctorCategory

/-- Every functor lifting against the simplicial generating cofibrations is a local
fibration. Strict object surjectivity, not merely essential surjectivity, is used here. -/
theorem isLocalFibration_of_rlp {A B : SCat.{u}} (F : A ⟶ B) (h : generatingCofibrations.rlp F) :
    IsLocalFibration F := by
  refine ⟨fibration_map_of_rlp F h, ?_⟩
  have := componentFunctor_isEquivalence_of_rlp F h
  intro x y e
  obtain ⟨t, ht⟩ := ((rlp_generatingCofibrations_iff F).1 h).1 (show B from y)
  change (componentFunctor F).obj (of t) = y at ht
  subst y
  refine ⟨of t, (componentFunctor F).preimageIso e, ?_⟩
  exact IsHomLift.of_fac _ _ _ rfl rfl (by simp)

end LeanFormalizations.Quasicategories.SimplicialLocalFibration
