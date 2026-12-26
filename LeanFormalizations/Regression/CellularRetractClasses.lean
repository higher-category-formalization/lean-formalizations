module

import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.Types.Basic

/-! RV C.2.4. This is a stock-only receiver for the two generated classes.
    "Sequential" is displayed separately if read as specifically countable.
    No equality with a left orthogonal, nor any equality of the two readings,
    is used or asserted. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

universe w v u
namespace RVC24Stock
variable {C : Type u} [Category.{v} C] (J : MorphismProperty C)
variable {A B : C} (f : A ⟶ B)

-- Each stage is literally a pushout of a coproduct of the generators.
private theorem stage_mem :
    (coproducts.{w} J).pushouts f ↔
      ∃ (U V : C) (p : U ⟶ V) (i : U ⟶ A) (j : V ⟶ B)
        (_ : ∃ T : Type w, J.colimitsOfShape (Discrete T) p),
        IsPushout i p f j := by
  constructor
  · rintro ⟨U, V, p, i, j, hp, sq⟩
    exact ⟨U, V, p, i, j, (coproducts_iff J p).mp hp, sq⟩
  · rintro ⟨U, V, p, i, j, hp, sq⟩
    exact ⟨U, V, p, i, j, (coproducts_iff J p).mpr hp, sq⟩

-- The coproduct receiver acts on actual coproduct cocones, not merely objects.
private theorem coproduct_from_cocones {T : Type w}
    (F G : Discrete T ⥤ C) (s : Cocone F) (t : Cocone G)
    (hs : IsColimit s) (ht : IsColimit t) (a : F ⟶ G)
    (ha : J.functorCategory (Discrete T) a) (p : s.pt ⟶ t.pt)
    (comm : ∀ i, s.ι.app i ≫ p = a.app i ≫ t.ι.app i) :
    coproducts.{w} J p :=
  (coproducts_iff J p).mpr
    ⟨T, colimitsOfShape.mk' F G s t hs ht a ha p comm⟩

-- The complete class of cells in the specified indexing universe.
private theorem cell_mem :
    transfiniteCompositions.{w} (coproducts.{w} J).pushouts f ↔
      ∃ (T : Type w) (_ : LinearOrder T) (_ : SuccOrder T)
        (_ : OrderBot T) (_ : WellFoundedLT T),
        Nonempty ((coproducts.{w} J).pushouts.TransfiniteCompositionOfShape T f) :=
  transfiniteCompositions_iff _ _

-- All genuine successor arrows of such a transfinite composition are stage maps.
private theorem successor_stage {T : Type w} [LinearOrder T] [SuccOrder T]
    [OrderBot T] [WellFoundedLT T]
    (h : (coproducts.{w} J).pushouts.TransfiniteCompositionOfShape T f)
    (i : T) (hi : ¬ IsMax i) :
    (coproducts.{w} J).pushouts (h.F.map (homOfLE (Order.le_succ i))) :=
  h.map_mem i hi

-- The transfinite reading of J-cof: actual retracts in the arrow category.
private theorem cof_retract_mem :
    (transfiniteCompositions.{w} (coproducts.{w} J).pushouts).retracts f ↔
      ∃ (U V : C) (p : U ⟶ V) (_ : RetractArrow f p)
        (T : Type w) (_ : LinearOrder T) (_ : SuccOrder T)
        (_ : OrderBot T) (_ : WellFoundedLT T),
        Nonempty ((coproducts.{w} J).pushouts.TransfiniteCompositionOfShape T p) := by
  simp only [MorphismProperty.retracts, transfiniteCompositions_iff,
    transfiniteCompositionsOfShape]

-- The strictly countable (N-indexed) reading, if intended by "sequential".
-- It is kept independent of the unrestricted transfinite expression.
private theorem cof_countable_retract_mem :
    ((coproducts.{w} J).pushouts.transfiniteCompositionsOfShape ℕ).retracts f ↔
      ∃ (U V : C) (p : U ⟶ V) (_ : RetractArrow f p),
        Nonempty ((coproducts.{w} J).pushouts.TransfiniteCompositionOfShape ℕ p) :=
  Iff.rfl

-- A specified generator gives a literal one-stage (Fin 2) cell complex.
private theorem generator_one_stage (hf : J f) :
    Nonempty ((coproducts.{w} J).pushouts.TransfiniteCompositionOfShape (Fin 2) f) := by
  have hp : (coproducts.{w} J).pushouts f :=
    (le_pushouts _) f ((le_coproducts J) f hf)
  exact ⟨MorphismProperty.TransfiniteCompositionOfShape.ofMem f hp⟩

-- Real nonidentity arrow in Type, with an actual singleton generating class.
private def collapse : Bool ⟶ Bool := TypeCat.ofHom fun _ => false
private abbrev generator : MorphismProperty (Type) := MorphismProperty.single collapse

private theorem collapse_ne_identity : collapse ≠ 𝟙 Bool := by
  intro h
  have e : false = true := congrArg (fun k : Bool ⟶ Bool => k true) h
  exact Bool.false_ne_true e

private theorem collapse_in_generator : generator collapse :=
  MorphismProperty.prop_single collapse

private theorem identity_not_generator : ¬ generator (𝟙 Bool) := by
  intro h
  change (MorphismProperty.ofHoms (fun _ : Unit => collapse)) (𝟙 Bool) at h
  obtain ⟨_, e⟩ := (MorphismProperty.ofHoms_iff _ _).mp h
  exact collapse_ne_identity ((Arrow.mk_inj _ _).mp e).symm

private theorem moving_one_stage :
    Nonempty ((coproducts.{0} generator).pushouts.TransfiniteCompositionOfShape
      (Fin 2) collapse) := by
  have hp : (coproducts.{0} generator).pushouts collapse :=
    (le_pushouts _) collapse ((le_coproducts generator) collapse collapse_in_generator)
  exact ⟨MorphismProperty.TransfiniteCompositionOfShape.ofMem collapse hp⟩

private theorem moving_cell_mem :
    transfiniteCompositions.{0} (coproducts.{0} generator).pushouts collapse :=
  (transfiniteCompositionsOfShape_le_transfiniteCompositions _ (Fin 2))
    collapse moving_one_stage

private theorem moving_cof_mem :
    (transfiniteCompositions.{0} (coproducts.{0} generator).pushouts).retracts collapse :=
  (le_retracts _) collapse moving_cell_mem

-- Identity arises from the genuine empty-stage (Fin 1) composition,
-- even though it is not a member of this generating singleton.
private theorem moving_zero_stage :
    Nonempty ((coproducts.{0} generator).pushouts.TransfiniteCompositionOfShape
      (Fin 1) (𝟙 Bool)) :=
  ⟨MorphismProperty.TransfiniteCompositionOfShape.id _ Bool⟩

private theorem moving_identity_cell :
    transfiniteCompositions.{0} (coproducts.{0} generator).pushouts (𝟙 Bool) :=
  (transfiniteCompositionsOfShape_le_transfiniteCompositions _ (Fin 1))
    (𝟙 Bool) moving_zero_stage

#check MorphismProperty.coproducts
#check MorphismProperty.coproducts_iff
#check MorphismProperty.colimitsOfShape.mk'
#check MorphismProperty.pushouts
#check MorphismProperty.pushouts_mk
#check MorphismProperty.transfiniteCompositionsOfShape
#check MorphismProperty.transfiniteCompositions
#check MorphismProperty.transfiniteCompositions_iff
#check MorphismProperty.TransfiniteCompositionOfShape.map_mem
#check MorphismProperty.TransfiniteCompositionOfShape.ofMem
#check MorphismProperty.TransfiniteCompositionOfShape.id
#check MorphismProperty.retracts

#print axioms stage_mem
#print axioms coproduct_from_cocones
#print axioms cell_mem
#print axioms successor_stage
#print axioms cof_retract_mem
#print axioms cof_countable_retract_mem
#print axioms generator_one_stage
#print axioms collapse_ne_identity
#print axioms collapse_in_generator
#print axioms identity_not_generator
#print axioms moving_one_stage
#print axioms moving_cell_mem
#print axioms moving_cof_mem
#print axioms moving_zero_stage
#print axioms moving_identity_cell
end RVC24Stock
