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

/-- The source enrichment includes as the source block of the collage. -/
@[expose] noncomputable def sourceInclusion :
    EnrichedFunctor SSet.{u} C (SimplicialEnrichedCollage F) where
  obj := source F
  map _ _ := 𝟙 _
  map_id c := by
    change eId SSet.{u} c ≫ 𝟙 _ = eId SSet.{u} c
    rw [Category.comp_id]
  map_comp a b c := by
    change eComp SSet.{u} a b c ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} a b c
    simp

/-- The target enrichment includes as the target block of the collage. -/
@[expose] noncomputable def targetInclusion :
    EnrichedFunctor SSet.{u} D (SimplicialEnrichedCollage F) where
  obj := target F
  map _ _ := 𝟙 _
  map_id d := by
    change eId SSet.{u} d ≫ 𝟙 _ = eId SSet.{u} d
    rw [Category.comp_id]
  map_comp a b c := by
    change eComp SSet.{u} a b c ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} a b c
    simp

set_option backward.isDefEq.respectTransparency false in
/-- The identity collage maps to the collage of `F` by keeping the source block and applying
`F` to the target block and the forward mixed homs. -/
@[expose] noncomputable def identityCollageMap :
    EnrichedFunctor SSet.{u} (SimplicialEnrichedCollage (EnrichedFunctor.id SSet.{u} C))
      (SimplicialEnrichedCollage F) where
  obj
    | .inl c => source F c
    | .inr c => target F (F.obj c)
  map
    | .inl _, .inl _ => 𝟙 _
    | .inl c, .inr c' => F.map c c'
    | .inr _, .inl _ => 𝟙 _
    | .inr c, .inr c' => F.map c c'
  map_id := by
    rintro (c | c)
    · change eId SSet.{u} c ≫ 𝟙 _ = eId SSet.{u} c
      rw [Category.comp_id]
    · exact F.map_id c
  map_comp := by
    rintro (a | a) (b | b) (c | c)
    all_goals
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
    all_goals try first
      | exact (empty_obj_elim f).elim
      | exact (empty_obj_elim g).elim
    · rfl
    · exact map_composition_at F a b c n f g
    · exact map_composition_at F a b c n f g
    · exact map_composition_at F a b c n f g

/-- The actual target endpoint square of the identity collage map commutes. -/
theorem targetInclusion_comp_identityCollageMap :
    (targetInclusion (EnrichedFunctor.id SSet.{u} C)).comp SSet.{u} (identityCollageMap F) =
      F.comp SSet.{u} (targetInclusion F) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun a b ↦ ?_
  change (𝟙 _ ≫ F.map a b) ≫ eqToHom _ = F.map a b ≫ 𝟙 _
  simp

/-- The actual identity-collage comparison sends the distinguished edge to the mixed edge. -/
theorem mixedEdge_identityCollageMap (c : C) :
    let I := EnrichedFunctor.id SSet.{u} C
    mixedEdge I c ≫ (identityCollageMap F).map (source I c) (target I c) = mixedEdge F c :=
  F.map_id c

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition with the mixed edge on a source hom gives the actual hom map of the functor. -/
theorem mixedEdge_postcomp (a b : C) :
    (ρ_ (a ⟶[SSet.{u}] b)).inv ≫ (a ⟶[SSet.{u}] b) ◁ mixedEdge F b ≫
      eComp SSet.{u} (source F a) (source F b) (target F (F.obj b)) =
        F.map a b := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro f
  change (eComp SSet.{u} (F.obj a) (F.obj b) (F.obj b)).app n
    ((F.map a b).app n f, (eId SSet.{u} (F.obj b)).app n PUnit.unit) = _
  exact congrArg (fun g : (F.obj a ⟶[SSet.{u}] F.obj b) ⟶ F.obj a ⟶[SSet.{u}] F.obj b ↦
    g.app n ((F.map a b).app n f)) (e_comp_id SSet.{u} (F.obj a) (F.obj b))

section

variable {E : Type*} [EnrichedCategory SSet.{u} E]
variable (G : EnrichedFunctor SSet.{u} (SimplicialEnrichedCollage F) E)

set_option backward.isDefEq.respectTransparency false in
/-- In an enriched functor out of the collage, a mixed hom map is the target hom map
precomposed with the image of the distinguished edge. -/
theorem mixedEdge_precomp_map (a : C) (d : D) :
    (λ_ (F.obj a ⟶[SSet.{u}] d)).inv ≫
      ((mixedEdge F a ≫ G.map (source F a) (target F (F.obj a))) ⊗ₘ
        G.map (target F (F.obj a)) (target F d)) ≫
      eComp SSet.{u} (G.obj (source F a)) (G.obj (target F (F.obj a))) (G.obj (target F d)) =
        G.map (source F a) (target F d) := by
  calc
    _ = ((λ_ (F.obj a ⟶[SSet.{u}] d)).inv ≫ mixedEdge F a ▷ _ ≫
        eComp SSet.{u} (source F a) (target F (F.obj a)) (target F d)) ≫
        G.map (source F a) (target F d) := by
      simp only [Category.assoc, G.map_comp, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        Category.id_comp]
    _ = _ := by simp only [mixedEdge_precomp, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- In an enriched functor out of the collage, postcomposition by a bridge image on a source
hom agrees with the image of the corresponding mixed hom after the original functor map. -/
theorem mixedEdge_postcomp_map (a b : C) :
    (ρ_ (a ⟶[SSet.{u}] b)).inv ≫
      (G.map (source F a) (source F b) ⊗ₘ
        (mixedEdge F b ≫ G.map (source F b) (target F (F.obj b)))) ≫
      eComp SSet.{u} (G.obj (source F a)) (G.obj (source F b)) (G.obj (target F (F.obj b))) =
        F.map a b ≫ G.map (source F a) (target F (F.obj b)) := by
  calc
    _ = ((ρ_ (a ⟶[SSet.{u}] b)).inv ≫ (a ⟶[SSet.{u}] b) ◁ mixedEdge F b ≫
        eComp SSet.{u} (source F a) (source F b) (target F (F.obj b))) ≫
        G.map (source F a) (target F (F.obj b)) := by
      simp only [Category.assoc, G.map_comp, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        Category.id_comp]
    _ = _ := by simp only [mixedEdge_postcomp]

end

section Descent

variable {E : Type*} [EnrichedCategory SSet.{u} E]
variable (S : EnrichedFunctor SSet.{u} C E) (T : EnrichedFunctor SSet.{u} D E)
variable (α : GradedNatTrans (𝟙_ (Center SSet.{u})) S (F.comp SSet.{u} T))

set_option backward.isDefEq.respectTransparency false in
private theorem naturality_at (a b : C) (n : SimplexCategoryᵒᵖ) (f : (a ⟶[SSet.{u}] b).obj n) :
    (eComp SSet.{u} (S.obj a) (S.obj b) (T.obj (F.obj b))).app n
      ((S.map a b).app n f, (α.app b).app n PUnit.unit) =
    (eComp SSet.{u} (S.obj a) (T.obj (F.obj a)) (T.obj (F.obj b))).app n
      ((α.app a).app n PUnit.unit, (T.map _ _).app n ((F.map a b).app n f)) :=
  congrArg (fun k : ((𝟙_ SSet.{u}) ⊗ (a ⟶[SSet.{u}] b)) ⟶
    S.obj a ⟶[SSet.{u}] T.obj (F.obj b) ↦ k.app n (PUnit.unit, f)) (α.naturality a b)

set_option backward.isDefEq.respectTransparency false in
/-- Extend two enriched functors along the inclusions using a transformation natural on
the full simplicial homs. Forward mixed maps compose the given component with the target map. -/
@[expose] noncomputable def desc : EnrichedFunctor SSet.{u} (SimplicialEnrichedCollage F) E where
  obj
    | .inl a => S.obj a
    | .inr d => T.obj d
  map
    | .inl a, .inl b => S.map a b
    | .inl a, .inr d => (λ_ (F.obj a ⟶[SSet.{u}] d)).inv ≫ (α.app a ⊗ₘ T.map _ _) ≫
        eComp SSet.{u} (S.obj a) (T.obj (F.obj a)) (T.obj d)
    | .inr _, .inl _ => emptyIsInitial.to _
    | .inr d, .inr e => T.map d e
  map_id := by
    rintro (a | d)
    · exact S.map_id a
    · exact T.map_id d
  map_comp := by
    rintro (a | a) (b | b) (c | c)
    all_goals
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
    all_goals try first
      | exact (empty_obj_elim f).elim
      | exact (empty_obj_elim g).elim
    · exact map_composition_at S a b c n f g
    · change (eComp SSet.{u} (S.obj a) (T.obj (F.obj a)) (T.obj c)).app n
        ((α.app a).app n PUnit.unit, (T.map (F.obj a) c).app n
          ((eComp SSet.{u} (F.obj a) (F.obj b) c).app n ((F.map a b).app n f, g))) = _
      rw [map_composition_at, ← composition_assoc_at, ← naturality_at]
      exact composition_assoc_at _ _ _ _ n _ _ _
    · change (eComp SSet.{u} (S.obj a) (T.obj (F.obj a)) (T.obj c)).app n
        ((α.app a).app n PUnit.unit, (T.map (F.obj a) c).app n
          ((eComp SSet.{u} (F.obj a) b c).app n (f, g))) = _
      rw [map_composition_at, ← composition_assoc_at]
      rfl
    · exact map_composition_at T a b c n f g

/-- The descent functor restricts to the given source functor. -/
theorem sourceInclusion_comp_desc :
    (sourceInclusion F).comp SSet.{u} (desc F S T α) = S := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun a b ↦ ?_
  change (𝟙 _ ≫ S.map a b) ≫ eqToHom _ = S.map a b
  simp

/-- The descent functor restricts to the given target functor. -/
theorem targetInclusion_comp_desc :
    (targetInclusion F).comp SSet.{u} (desc F S T α) = T := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun a b ↦ ?_
  change (𝟙 _ ≫ T.map a b) ≫ eqToHom _ = T.map a b
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The descent functor sends the distinguished mixed edge to the prescribed component. -/
theorem mixedEdge_desc (a : C) :
    mixedEdge F a ≫ (desc F S T α).map (source F a) (target F (F.obj a)) = α.app a := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  change (eComp SSet.{u} (S.obj a) (T.obj (F.obj a)) (T.obj (F.obj a))).app n
    ((α.app a).app n PUnit.unit,
      (eId SSet.{u} (F.obj a) ≫ T.map _ _).app n PUnit.unit) = _
  rw [T.map_id]
  exact congrArg (fun k : (S.obj a ⟶[SSet.{u}] T.obj (F.obj a)) ⟶
    S.obj a ⟶[SSet.{u}] T.obj (F.obj a) ↦ k.app n ((α.app a).app n PUnit.unit))
    (e_comp_id SSet.{u} (S.obj a) (T.obj (F.obj a)))

end Descent

section Classification

variable {E : Type*} [EnrichedCategory SSet.{u} E]

/-- The images of the bridges under an outgoing enriched functor are natural on the
whole source hom simplicial sets. -/
@[expose] noncomputable def bridgeTransform
    (G : EnrichedFunctor SSet.{u} (SimplicialEnrichedCollage F) E) :
    GradedNatTrans (𝟙_ (Center SSet.{u})) ((sourceInclusion F).comp SSet.{u} G)
      (F.comp SSet.{u} ((targetInclusion F).comp SSet.{u} G)) where
  app a := mixedEdge F a ≫ G.map (source F a) (target F (F.obj a))
  naturality a b := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨⟩, f⟩
    exact (congrArg (fun k : (a ⟶[SSet.{u}] b) ⟶
      G.obj (source F a) ⟶[SSet.{u}] G.obj (target F (F.obj b)) ↦ k.app n f)
      (mixedEdge_postcomp_map F G a b)).trans
        (congrArg (fun k : (F.obj a ⟶[SSet.{u}] F.obj b) ⟶
          G.obj (source F a) ⟶[SSet.{u}] G.obj (target F (F.obj b)) ↦
          k.app n ((F.map a b).app n f)) (mixedEdge_precomp_map F G a (F.obj b))).symm

/-- An enriched functor on the collage is recovered from its restrictions and bridge images. -/
theorem desc_bridgeTransform (G : EnrichedFunctor SSet.{u} (SimplicialEnrichedCollage F) E) :
    desc F ((sourceInclusion F).comp SSet.{u} G) ((targetInclusion F).comp SSet.{u} G)
      (bridgeTransform F G) = G := by
  refine EnrichedFunctor.ext SSet.{u} ?_ ?_
  · rintro (a | d) <;> rfl
  · rintro (a | d) (b | e)
    · rfl
    · exact mixedEdge_precomp_map F G a e
    · exact emptyIsInitial.hom_ext _ _
    · rfl

/-- Restriction to the two blocks and evaluation at the bridges classify simplicial
enriched functors out of the collage. The inverse is enriched descent. -/
@[expose] noncomputable def collageFunctorEquiv :
    EnrichedFunctor SSet.{u} (SimplicialEnrichedCollage F) E ≃
      (Σ S : EnrichedFunctor SSet.{u} C E, Σ T : EnrichedFunctor SSet.{u} D E,
        GradedNatTrans (𝟙_ (Center SSet.{u})) S (F.comp SSet.{u} T)) where
  toFun G := ⟨(sourceInclusion F).comp SSet.{u} G, (targetInclusion F).comp SSet.{u} G,
    bridgeTransform F G⟩
  invFun X := desc F X.1 X.2.1 X.2.2
  left_inv := desc_bridgeTransform F
  right_inv := by
    rintro ⟨S, T, α⟩
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
    exact GradedNatTrans.ext (funext (mixedEdge_desc F S T α))

end Classification

section EndpointPushout

variable {E : Type*} [EnrichedCategory SSet.{u} E]

/-- Restricting descent to the identity collage precomposes the target functor with
the attaching map and keeps the source functor and transformation. -/
theorem identityCollageMap_comp_desc
    (S : EnrichedFunctor SSet.{u} C E) (T : EnrichedFunctor SSet.{u} D E)
    (α : GradedNatTrans (𝟙_ (Center SSet.{u})) S (F.comp SSet.{u} T)) :
    (identityCollageMap F).comp SSet.{u} (desc F S T α) =
      desc (EnrichedFunctor.id SSet.{u} C) S (F.comp SSet.{u} T) α := by
  refine EnrichedFunctor.ext SSet.{u} ?_ ?_
  · rintro (a | a) <;> rfl
  · rintro (a | a) (b | b) <;> rfl

/-- The target endpoint square is a strict pushout of simplicial enriched categories.
Compatible maps from the identity collage and the target extend uniquely. -/
theorem existsUnique_endpointPushout
    (G : EnrichedFunctor SSet.{u} (SimplicialEnrichedCollage (EnrichedFunctor.id SSet.{u} C)) E)
    (T : EnrichedFunctor SSet.{u} D E)
    (h : (targetInclusion (EnrichedFunctor.id SSet.{u} C)).comp SSet.{u} G =
      F.comp SSet.{u} T) :
    ∃! H : EnrichedFunctor SSet.{u} (SimplicialEnrichedCollage F) E,
      (identityCollageMap F).comp SSet.{u} H = G ∧ (targetInclusion F).comp SSet.{u} H = T := by
  let I := EnrichedFunctor.id SSet.{u} C
  obtain ⟨⟨S, U, α⟩, rfl⟩ := (collageFunctorEquiv I).symm.surjective G
  change U = F.comp SSet.{u} T at h
  subst U
  refine ⟨desc F S T α, ⟨identityCollageMap_comp_desc F S T α, targetInclusion_comp_desc F S T α⟩,
    ?_⟩
  rintro H ⟨hG, hT⟩
  obtain ⟨⟨R, V, β⟩, rfl⟩ := (collageFunctorEquiv F).symm.surjective H
  change V = T at hT
  subst V
  -- The target restrictions now agree. Injectivity of descent recovers the source and bridges.
  have he := (collageFunctorEquiv I (E := E)).symm.injective
    (show (collageFunctorEquiv I).symm ⟨R, F.comp SSet.{u} T, β⟩ =
      (collageFunctorEquiv I).symm ⟨S, F.comp SSet.{u} T, α⟩ from
        (identityCollageMap_comp_desc F R T β).symm.trans hG)
  obtain rfl := (Sigma.mk.inj he).1
  have he' := sigma_mk_injective he
  obtain rfl := sigma_mk_injective he'
  rfl

end EndpointPushout

end SimplicialEnrichedCollage

end LeanFormalizations.Quasicategories
