module

public import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
public import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty

/-!
# Pullbacks on the actual equivalence cores

When one core map is a Kan fibration, its pullback over a Kan core is Kan.
The universal property of the maximal Kan subcomplex then lifts the comparison
from this pullback to the core of the ambient pullback. Its two projections
are the original ones. See Riehl–Verity, Corollary 1.1.16 and the
maximal Kan subcomplex discussion in §1.1.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty
open scoped SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private theorem kanComplex_pullback_of_coreMap_fibration {X Y Z : SSet.{u}} [X.Quasicategory]
    {f : X ⟶ Z} {g : Y ⟶ Z} (hg : Fibration (equivalenceCoreMap g)) :
    (pullback (equivalenceCoreMap f) (equivalenceCoreMap g)).KanComplex := by
  let gf := equivalenceCoreMap g
  let ff := equivalenceCoreMap f
  let J := SSet.modelCategoryQuillen.J.{u}
  let : (equivalenceCore X : SSet.{u}).KanComplex := kanComplex_equivalenceCore X
  have hfst : J.rlp (pullback.fst ff gf) :=
    J.rlp.of_isPullback (IsPullback.of_hasPullback ff gf).flip
      ((SSet.modelCategoryQuillen.fibration_iff gf).1 hg)
  let : Fibration (pullback.fst ff gf) := (SSet.modelCategoryQuillen.fibration_iff _).2 hfst
  exact isFibrant_of_fibration (pullback.fst ff gf)

/-- The core of a supplied simplicial pullback is a pullback if one core map is a Kan fibration
and the opposite source is a quasicategory. -/
theorem isPullback_equivalenceCoreMap_of_fibration {P X Y Z : SSet.{u}} [X.Quasicategory]
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback p q f g) (hg : Fibration (equivalenceCoreMap g)) :
    IsPullback (equivalenceCoreMap p) (equivalenceCoreMap q)
      (equivalenceCoreMap f) (equivalenceCoreMap g) := by
  let ff := equivalenceCoreMap f
  let gf := equivalenceCoreMap g
  let pf := equivalenceCoreMap p
  let qf := equivalenceCoreMap q
  let K := pullback ff gf
  let : K.KanComplex := kanComplex_pullback_of_coreMap_fibration hg
  have hs : (pullback.fst ff gf ≫ (equivalenceCore X).ι) ≫ f =
      (pullback.snd ff gf ≫ (equivalenceCore Y).ι) ≫ g := by
    rw [Category.assoc, Category.assoc, ← equivalenceCoreMap_ι f, ← equivalenceCoreMap_ι g]
    change pullback.fst ff gf ≫ ff ≫ (equivalenceCore Z).ι =
      pullback.snd ff gf ≫ gf ≫ (equivalenceCore Z).ι
    rw [← Category.assoc, ← Category.assoc, pullback.condition]
  let l : K ⟶ P :=
    h.lift (pullback.fst ff gf ≫ (equivalenceCore X).ι) (pullback.snd ff gf ≫ (equivalenceCore Y).ι) hs
  let E := equivalenceCoreLiftEquiv K P
  let lc : K ⟶ (equivalenceCore P : SSet.{u}) := E.symm l
  have hl : lc ≫ (equivalenceCore P).ι = l := E.apply_symm_apply l
  have h₁ : lc ≫ pf = pullback.fst ff gf := by
    apply (cancel_mono (equivalenceCore X).ι).1
    change (lc ≫ equivalenceCoreMap p) ≫ (equivalenceCore X).ι = _
    rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc, hl]
    exact h.lift_fst _ _ _
  have h₂ : lc ≫ qf = pullback.snd ff gf := by
    apply (cancel_mono (equivalenceCore Y).ι).1
    change (lc ≫ equivalenceCoreMap q) ≫ (equivalenceCore Y).ι = _
    rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc, hl]
    exact h.lift_snd _ _ _
  have condition : pf ≫ ff = qf ≫ gf := by
    change equivalenceCoreFunctor.map p ≫ equivalenceCoreFunctor.map f =
      equivalenceCoreFunctor.map q ≫ equivalenceCoreFunctor.map g
    rw [← Functor.map_comp, ← Functor.map_comp, h.w]
  let desc (s : PullbackCone ff gf) : s.pt ⟶ (equivalenceCore P : SSet.{u}) :=
    pullback.lift s.fst s.snd s.condition ≫ lc
  have fac₁ (s : PullbackCone ff gf) : desc s ≫ pf = s.fst := by
    change (pullback.lift s.fst s.snd s.condition ≫ lc) ≫ pf = s.fst
    rw [Category.assoc, h₁, pullback.lift_fst]
  have fac₂ (s : PullbackCone ff gf) : desc s ≫ qf = s.snd := by
    change (pullback.lift s.fst s.snd s.condition ≫ lc) ≫ qf = s.snd
    rw [Category.assoc, h₂, pullback.lift_snd]
  refine IsPullback.of_isLimit' ⟨condition⟩
    (PullbackCone.IsLimit.mk condition desc fac₁ fac₂ (fun s m hm₁ hm₂ ↦ ?_))
  apply (cancel_mono (equivalenceCore P).ι).1
  apply h.hom_ext
  · simp only [Category.assoc, ← equivalenceCoreMap_ι]
    rw [← Category.assoc, ← Category.assoc, hm₁, fac₁]
  · simp only [Category.assoc, ← equivalenceCoreMap_ι]
    rw [← Category.assoc, ← Category.assoc, hm₂, fac₂]

/-- A supplied pullback along an isofibration of quasicategories is a pullback on actual cores. -/
theorem isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
    {P X Y Z : SSet.{u}} [X.Quasicategory] [Z.Quasicategory]
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback p q f g) (hg : quasicategoryIsofibrations g) :
    IsPullback (equivalenceCoreMap p) (equivalenceCoreMap q)
      (equivalenceCoreMap f) (equivalenceCoreMap g) :=
  isPullback_equivalenceCoreMap_of_fibration h (fibration_equivalenceCoreMap_of_quasicategoryIsofibrations g hg)

end LeanFormalizations.Quasicategories
