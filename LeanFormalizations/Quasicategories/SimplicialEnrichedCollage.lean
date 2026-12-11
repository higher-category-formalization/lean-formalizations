module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Enriched.Basic

/-!
# The simplicial enriched collage of a functor

The two object blocks keep their original homs. A hom from the source
block to the target block is a hom out of its image under the functor.
A hom from the target block to the source block is empty. The mixed edge
given by the identity of the image induces the identity on homs to the
target block, as in the covariant form of
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L519-L525).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd)

universe u v w

namespace LeanFormalizations.Quasicategories

/-- The object type of a collage remembers which enriched functor defines its mixed homs. -/
@[expose] def SimplicialEnrichedCollage {C : Type v} {D : Type w}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    (_ : EnrichedFunctor SSet.{u} C D) : Type (max v w) :=
  C ⊕ D

namespace SimplicialEnrichedCollage

variable {C : Type v} {D : Type w} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
variable (F : EnrichedFunctor SSet.{u} C D)

/-- An object in the source block of the collage. -/
@[expose] def source (c : C) : SimplicialEnrichedCollage F := Sum.inl c

/-- An object in the target block of the collage. -/
@[expose] def target (d : D) : SimplicialEnrichedCollage F := Sum.inr d

/-- The empty simplicial set used by the reverse mixed homs. -/
abbrev empty : SSet.{u} := (⊥ : (𝟙_ SSet.{u}).Subcomplex)

/-- The reverse mixed hom is an initial simplicial set. -/
def emptyIsInitial : IsInitial (empty.{u}) := Subcomplex.isInitialBot

/-- The four blocks of the actual simplicial hom. -/
@[expose] def hom : SimplicialEnrichedCollage F → SimplicialEnrichedCollage F → SSet.{u}
  | .inl c, .inl c' => c ⟶[SSet.{u}] c'
  | .inl c, .inr d => F.obj c ⟶[SSet.{u}] d
  | .inr _, .inl _ => empty
  | .inr d, .inr d' => d ⟶[SSet.{u}] d'

/-- The actual hom composition uses the functor on the source-side input of a mixed pair. -/
@[expose] noncomputable def composition :
    (x y z : SimplicialEnrichedCollage F) → (hom F x y ⊗ hom F y z) ⟶ hom F x z
  | .inl c, .inl c', .inl c'' => eComp SSet.{u} c c' c''
  | .inl c, .inl c', .inr d => (F.map c c' ▷ _) ≫ eComp SSet.{u} (F.obj c) (F.obj c') d
  | .inl c, .inr d, .inr d' => eComp SSet.{u} (F.obj c) d d'
  | .inr d, .inr d', .inr d'' => eComp SSet.{u} d d' d''
  | .inr _, .inl _, _ => fst _ _ ≫ emptyIsInitial.to _
  | .inl _, .inr _, .inl _ => snd _ _ ≫ emptyIsInitial.to _
  | .inr _, .inr _, .inl _ => snd _ _ ≫ emptyIsInitial.to _

private theorem empty_obj_elim {n : SimplexCategoryᵒᵖ} (x : empty.{u}.obj n) : False := by
  exact x.property

set_option backward.isDefEq.respectTransparency false in
private theorem composition_assoc_at {E : Type*} [EnrichedCategory SSet.{u} E]
    (a b c d : E) (n : SimplexCategoryᵒᵖ) (f : (a ⟶[SSet.{u}] b).obj n)
    (g : (b ⟶[SSet.{u}] c).obj n) (h : (c ⟶[SSet.{u}] d).obj n) :
    (eComp SSet.{u} a c d).app n ((eComp SSet.{u} a b c).app n (f, g), h) =
      (eComp SSet.{u} a b d).app n (f, (eComp SSet.{u} b c d).app n (g, h)) :=
  congrArg (fun k : ((a ⟶[SSet.{u}] b) ⊗ (b ⟶[SSet.{u}] c) ⊗ (c ⟶[SSet.{u}] d)) ⟶
    a ⟶[SSet.{u}] d ↦ k.app n (f, g, h)) (e_assoc SSet.{u} a b c d)

set_option backward.isDefEq.respectTransparency false in
private theorem map_composition_at (a b c : C) (n : SimplexCategoryᵒᵖ)
    (f : (a ⟶[SSet.{u}] b).obj n) (g : (b ⟶[SSet.{u}] c).obj n) :
    (F.map a c).app n ((eComp SSet.{u} a b c).app n (f, g)) =
      (eComp SSet.{u} (F.obj a) (F.obj b) (F.obj c)).app n
        ((F.map a b).app n f, (F.map b c).app n g) :=
  congrArg (fun k : ((a ⟶[SSet.{u}] b) ⊗ (b ⟶[SSet.{u}] c)) ⟶
    F.obj a ⟶[SSet.{u}] F.obj c ↦ k.app n (f, g)) (F.map_comp a b c)

set_option backward.isDefEq.respectTransparency false in
noncomputable instance : EnrichedCategory SSet.{u} (SimplicialEnrichedCollage F) where
  Hom := hom F
  id
    | .inl c => eId SSet.{u} c
    | .inr d => eId SSet.{u} d
  comp := composition F
  id_comp := by
    rintro (c | d) (c' | d')
    · exact e_id_comp SSet.{u} c c'
    · dsimp only [hom, composition]
      rw [← comp_whiskerRight_assoc, F.map_id]
      exact e_id_comp SSet.{u} (F.obj c) d'
    · exact emptyIsInitial.hom_ext _ _
    · exact e_id_comp SSet.{u} d d'
  comp_id := by
    rintro (c | d) (c' | d')
    · exact e_comp_id SSet.{u} c c'
    · exact e_comp_id SSet.{u} (F.obj c) d'
    · exact emptyIsInitial.hom_ext _ _
    · exact e_comp_id SSet.{u} d d'
  assoc := by
    rintro (a | a) (b | b) (c | c) (d | d)
    all_goals
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g, h⟩
    all_goals try first
      | exact (empty_obj_elim f).elim
      | exact (empty_obj_elim g).elim
      | exact (empty_obj_elim h).elim
      | exact composition_assoc_at _ _ _ _ n f g h
      | exact composition_assoc_at _ _ _ _ n ((F.map _ _).app n f) g h
    change (eComp SSet.{u} (F.obj a) (F.obj c) d).app n
        ((F.map a c).app n ((eComp SSet.{u} a b c).app n (f, g)), h) =
      (eComp SSet.{u} (F.obj a) (F.obj b) d).app n
        ((F.map a b).app n f, (eComp SSet.{u} (F.obj b) (F.obj c) d).app n ((F.map b c).app n g, h))
    rw [map_composition_at]
    exact composition_assoc_at _ _ _ _ n _ _ _

/-- The actual mixed edge from a source object to its image in the target block. -/
noncomputable def mixedEdge (c : C) :
    (𝟙_ SSet.{u}) ⟶ source F c ⟶[SSet.{u}] target F (F.obj c) :=
  eId SSet.{u} (F.obj c)

/-- Precomposition by the mixed edge acts as the identity on the actual mixed hom into any target. -/
theorem mixedEdge_precomp (c : C) (d : D) :
    (λ_ (F.obj c ⟶[SSet.{u}] d)).inv ≫ mixedEdge F c ▷ _ ≫
      eComp SSet.{u} (source F c) (target F (F.obj c)) (target F d) =
        𝟙 (F.obj c ⟶[SSet.{u}] d) :=
  e_id_comp SSet.{u} (F.obj c) d

end SimplicialEnrichedCollage

end LeanFormalizations.Quasicategories
