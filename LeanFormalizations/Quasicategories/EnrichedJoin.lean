module

public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty

/-!
# Joins of enriched categories

In the join the two full blocks have terminal homs from left to right and
initial homs from right to left. This is the enriched construction for the
simplicial and topological nerve comparisons in HTT §1.2.8, pp. 40–41.

The presentation below records the intrinsic conditions on two inclusions.
The construction works over a cartesian monoidal category with strict
initial objects. A pair of enriched functors into any common target extends
uniquely when all the forward homs between their images are terminal.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd toUnit isTerminalTensorUnit)

universe w v u₁ u₂ u₃ u₄ u₅ u₆

namespace LeanFormalizations.Quasicategories

noncomputable section

/-- Two enriched inclusions exhibiting their target as a join. Each object lies
in exactly one block with a unique preimage in that block. -/
structure EnrichedJoinPresentation (V : Type w) [Category.{v} V] [MonoidalCategory V]
    {C : Type u₁} {D : Type u₂} {E : Type u₃}
    [EnrichedCategory V C] [EnrichedCategory V D] [EnrichedCategory V E]
    (i : EnrichedFunctor V C E) (j : EnrichedFunctor V D E) where
  objects : Function.Bijective (Sum.elim i.obj j.obj)
  left : ∀ c c', IsIso (i.map c c')
  right : ∀ d d', IsIso (j.map d d')
  forward : ∀ c d, IsTerminal (i.obj c ⟶[V] j.obj d)
  backward : ∀ d c, IsInitial (j.obj d ⟶[V] i.obj c)

/-- Objects of the join of two enriched categories. -/
inductive EnrichedJoin (C : Type u₁) (D : Type u₂) : Type (max u₁ u₂)
  | left (x : C)
  | right (y : D)

namespace EnrichedJoin

variable (V : Type w) [Category.{v} V] [CartesianMonoidalCategory V] [HasInitial V]
  {C : Type u₁} {D : Type u₂} [EnrichedCategory V C] [EnrichedCategory V D]

/-- The four enriched hom objects, with the monoidal unit as the terminal object. -/
@[expose] def hom : EnrichedJoin C D → EnrichedJoin C D → V
  | .left x, .left y => x ⟶[V] y
  | .left _, .right _ => 𝟙_ V
  | .right _, .left _ => ⊥_ V
  | .right x, .right y => x ⟶[V] y

/-- Identity elements in the two original blocks. -/
@[expose] def identity : (x : EnrichedJoin C D) → 𝟙_ V ⟶ hom V x x
  | .left x => eId V x
  | .right y => eId V y

/-- Composition uses the original compositions, the unique map into the
unit, or projection to a reverse initial hom followed by its unique map. -/
@[expose] def composition : (x y z : EnrichedJoin C D) →
    (hom V x y ⊗ hom V y z) ⟶ hom V x z
  | .left x, .left y, .left z => eComp V x y z
  | .right x, .right y, .right z => eComp V x y z
  | .left _, _, .right _ => toUnit _
  | .right _, .left _, _ => fst _ _ ≫ initial.to _
  | .left _, .right _, .left _ => snd _ _ ≫ initial.to _
  | .right _, .right _, .left _ => snd _ _ ≫ initial.to _

variable [HasStrictInitialObjects V]

/-- The join carries the enrichment with its prescribed four hom blocks. -/
instance : EnrichedCategory V (EnrichedJoin C D) where
  Hom := hom V
  id := identity V
  comp := composition V
  id_comp := by
    rintro (x | x) (y | y)
    · exact e_id_comp V x y
    · exact isTerminalTensorUnit.hom_ext _ _
    · exact initialIsInitial.hom_ext _ _
    · exact e_id_comp V x y
  comp_id := by
    rintro (x | x) (y | y)
    · exact e_comp_id V x y
    · exact isTerminalTensorUnit.hom_ext _ _
    · exact initialIsInitial.hom_ext _ _
    · exact e_comp_id V x y
  assoc := by
    rintro (w | w) (x | x) (y | y) (z | z)
    all_goals first
      | exact e_assoc V w x y z
      | exact isTerminalTensorUnit.hom_ext _ _
      | exact (IsInitial.ofStrict (fst _ _) initialIsInitial).hom_ext _ _
      | exact (IsInitial.ofStrict (snd _ _ ≫ fst _ _) initialIsInitial).hom_ext _ _
      | exact (IsInitial.ofStrict (snd _ _ ≫ snd _ _) initialIsInitial).hom_ext _ _

section Inclusions

variable (C D)

/-- Inclusion of the left enriched category. -/
@[expose] def inclLeft : EnrichedFunctor V C (EnrichedJoin C D) where
  obj := left
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := (EnrichedFunctor.id V C).map_comp x y z

/-- Inclusion of the right enriched category. -/
@[expose] def inclRight : EnrichedFunctor V D (EnrichedJoin C D) where
  obj := right
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := (EnrichedFunctor.id V D).map_comp x y z

/-- The canonical inclusions satisfy all four enriched hom conditions. -/
def presentation : EnrichedJoinPresentation V (inclLeft V C D) (inclRight V C D) where
  objects := by
    let e : C ⊕ D ≃ EnrichedJoin C D :=
      { toFun := Sum.elim left right
        invFun := fun | .left x => .inl x | .right y => .inr y
        left_inv := by rintro (_ | _) <;> rfl
        right_inv := by rintro (_ | _) <;> rfl }
    exact e.bijective
  left x y := inferInstanceAs (IsIso (𝟙 (x ⟶[V] y)))
  right x y := inferInstanceAs (IsIso (𝟙 (x ⟶[V] y)))
  forward _ _ := isTerminalTensorUnit
  backward _ _ := initialIsInitial

end Inclusions

section Extension

variable {E : Type u₃} [EnrichedCategory V E]
  (F : EnrichedFunctor V C E) (G : EnrichedFunctor V D E)
  (h : ∀ x y, IsTerminal (F.obj x ⟶[V] G.obj y))

/-- The object map for extension from the two blocks. -/
@[expose] def descObj : EnrichedJoin C D → E
  | .left x => F.obj x
  | .right y => G.obj y

/-- The mixed maps are forced by terminality in the target and
initiality in the source, respectively. -/
@[expose] def descMap : (x y : EnrichedJoin C D) →
    (x ⟶[V] y) ⟶ descObj V F G x ⟶[V] descObj V F G y
  | .left x, .left y => F.map x y
  | .left x, .right y => (h x y).from _
  | .right _, .left _ => initial.to _
  | .right x, .right y => G.map x y

/-- Extend a pair of enriched functors with terminal forward homs. -/
@[expose] def desc : EnrichedFunctor V (EnrichedJoin C D) E where
  obj := descObj V F G
  map := descMap V F G h
  map_id := by
    rintro (x | x)
    · exact F.map_id x
    · exact G.map_id x
  map_comp := by
    rintro (x | x) (y | y) (z | z)
    all_goals first
      | exact F.map_comp x y z
      | exact G.map_comp x y z
      | exact (h x z).hom_ext _ _
      | exact (IsInitial.ofStrict (fst _ _) initialIsInitial).hom_ext _ _
      | exact (IsInitial.ofStrict (snd _ _) initialIsInitial).hom_ext _ _

/-- The left restriction of the extension is the original functor. -/
theorem inclLeft_comp_desc : (inclLeft V C D).comp V (desc V F G h) = F := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro x y
  change (𝟙 _ ≫ F.map x y) ≫ 𝟙 _ = F.map x y
  rw [Category.id_comp, Category.comp_id]

/-- The right restriction of the extension is the original functor. -/
theorem inclRight_comp_desc : (inclRight V C D).comp V (desc V F G h) = G := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro x y
  change (𝟙 _ ≫ G.map x y) ≫ 𝟙 _ = G.map x y
  rw [Category.id_comp, Category.comp_id]

include h in
/-- The extension is the unique enriched functor with these restrictions. -/
theorem existsUnique_desc :
    ∃! H : EnrichedFunctor V (EnrichedJoin C D) E,
      (inclLeft V C D).comp V H = F ∧ (inclRight V C D).comp V H = G := by
  refine ⟨desc V F G h, ⟨inclLeft_comp_desc V F G h, inclRight_comp_desc V F G h⟩, ?_⟩
  rintro H ⟨rfl, rfl⟩
  refine EnrichedFunctor.ext V ?_ ?_
  · rintro (_ | _) <;> rfl
  · rintro (x | x) (y | y)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (h x y).hom_ext _ _
    · exact initialIsInitial.hom_ext _ _
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

end Extension

section MapPair

variable {C' : Type u₄} {D' : Type u₅} [EnrichedCategory V C'] [EnrichedCategory V D']
  (F : EnrichedFunctor V C C') (G : EnrichedFunctor V D D')

/-- Action on joins of an arbitrary pair of enriched functors. -/
@[expose] def mapPair : EnrichedFunctor V (EnrichedJoin C D) (EnrichedJoin C' D') :=
  desc V (F.comp V (inclLeft V C' D')) (G.comp V (inclRight V C' D'))
    (fun _ _ ↦ isTerminalTensorUnit)

/-- The action on the join restricts to the first functor on the left. -/
theorem inclLeft_comp_mapPair :
    (inclLeft V C D).comp V (mapPair V F G) = F.comp V (inclLeft V C' D') :=
  inclLeft_comp_desc V _ _ _

/-- The action on the join restricts to the second functor on the right. -/
theorem inclRight_comp_mapPair :
    (inclRight V C D).comp V (mapPair V F G) = G.comp V (inclRight V C' D') :=
  inclRight_comp_desc V _ _ _

/-- Commutation with the two inclusions determines the induced enriched functor. -/
theorem mapPair_unique (H : EnrichedFunctor V (EnrichedJoin C D) (EnrichedJoin C' D'))
    (hl : (inclLeft V C D).comp V H = F.comp V (inclLeft V C' D'))
    (hr : (inclRight V C D).comp V H = G.comp V (inclRight V C' D')) :
    H = mapPair V F G :=
  (existsUnique_desc V (F.comp V (inclLeft V C' D')) (G.comp V (inclRight V C' D'))
    (fun _ _ ↦ isTerminalTensorUnit)).unique ⟨hl, hr⟩
    ⟨inclLeft_comp_mapPair V F G, inclRight_comp_mapPair V F G⟩

variable (C D) in
/-- The join of two identity enriched functors acts by the identity. -/
theorem mapPair_id :
    mapPair V (EnrichedFunctor.id V C) (EnrichedFunctor.id V D) =
      EnrichedFunctor.id V (EnrichedJoin C D) := by
  refine EnrichedFunctor.ext V ?_ ?_
  · rintro (_ | _) <;> rfl
  · rintro (x | x) (y | y)
    · exact (Category.comp_id _).trans (Category.comp_id _)
    · exact isTerminalTensorUnit.hom_ext _ _
    · exact initialIsInitial.hom_ext _ _
    · exact (Category.comp_id _).trans (Category.comp_id _)

/-- Taking joins of enriched functors respects composition in both variables. -/
theorem mapPair_comp {C'' : Type u₃} {D'' : Type u₆}
    [EnrichedCategory V C''] [EnrichedCategory V D'']
    (F' : EnrichedFunctor V C' C'') (G' : EnrichedFunctor V D' D'') :
    mapPair V (F.comp V F') (G.comp V G') =
      (mapPair V F G).comp V (mapPair V F' G') := by
  refine EnrichedFunctor.ext V ?_ ?_
  · rintro (_ | _) <;> rfl
  · rintro (x | x) (y | y)
    · change ((F.map x y ≫ F'.map _ _) ≫ 𝟙 _) ≫ 𝟙 _ =
        (F.map x y ≫ 𝟙 _) ≫ (F'.map _ _ ≫ 𝟙 _)
      simp only [Category.comp_id]
    · exact isTerminalTensorUnit.hom_ext _ _
    · exact initialIsInitial.hom_ext _ _
    · change ((G.map x y ≫ G'.map _ _) ≫ 𝟙 _) ≫ 𝟙 _ =
        (G.map x y ≫ 𝟙 _) ≫ (G'.map _ _ ≫ 𝟙 _)
      simp only [Category.comp_id]

end MapPair

/-- Any simplicial set mapping to an initial simplicial set is empty.
This supplies the strictness needed to join simplicial categories. -/
instance (priority := low) sSetHasStrictInitialObjects : HasStrictInitialObjects SSet.{w} where
  out {I A} f hI := by
    have hA : IsInitial A := SSet.isInitialOfNotNonempty (by
      rintro ⟨x⟩
      let E : SSet.{w} := (⊥ : (𝟙_ SSet.{w}).Subcomplex)
      exact ((f ≫ hI.to E).app _ x).property)
    exact ⟨⟨hI.to A, hA.hom_ext _ _, hI.hom_ext _ _⟩⟩

/-- In particular the construction gives the join of arbitrary simplicial
categories without a fibrancy or nonemptiness assumption. -/
def simplicialPresentation (A : Type u₁) (B : Type u₂)
    [EnrichedCategory SSet.{w} A] [EnrichedCategory SSet.{w} B] :
    EnrichedJoinPresentation SSet.{w} (inclLeft SSet.{w} A B) (inclRight SSet.{w} A B) :=
  presentation _ _ _

end EnrichedJoin

end

end LeanFormalizations.Quasicategories
