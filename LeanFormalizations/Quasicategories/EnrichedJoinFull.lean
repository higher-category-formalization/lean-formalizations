module

public import LeanFormalizations.Quasicategories.EnrichedJoin
public import Mathlib.CategoryTheory.EpiMono

/-!
# Full enriched blocks detected by a map to a join

For the comparison in HTT §1.2.8, p. 41, a map from E to the join of A and B
recovers the two labels on the images of A and B. Suppose the two inclusions
into E have a unique extension into the join of E with itself, with the first
image on the left and the second on the right. Then the inclusions give
the disjoint sum decomposition of objects and isomorphisms on the pure homs.
The forward homs in E can be arbitrary.

Send each object of E into the copy of E indicated by its label. This functor
acts by the identity on every hom between objects of the same label. By
uniqueness it factors through the comparison, which gives the two conclusions.
Strictness of the initial object forces every reverse hom object to be
initial from the comparison alone.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd toUnit isTerminalTensorUnit)

universe w v u₁ u₂ u₃ u₄

namespace LeanFormalizations.Quasicategories.EnrichedJoin

noncomputable section

variable {V : Type w} [Category.{v} V] [CartesianMonoidalCategory V] [HasInitial V]
  [HasStrictInitialObjects V] {A : Type u₁} {B : Type u₂} {E : Type u₃}
  [EnrichedCategory V A] [EnrichedCategory V B] [EnrichedCategory V E]

private def copy (x : E) : EnrichedJoin A B → EnrichedJoin E E
  | .left _ => .left x
  | .right _ => .right x

private def copyMap (x y : E) : ∀ (s t : EnrichedJoin A B),
    ((x ⟶[V] y) ⟶ s ⟶[V] t) → ((x ⟶[V] y) ⟶ copy x s ⟶[V] copy y t)
  | .left _, .left _, _ => 𝟙 _
  | .right _, .right _, _ => 𝟙 _
  | .left _, .right _, _ => toUnit _
  | .right _, .left _, f => (IsInitial.ofStrict f initialIsInitial).to _

private theorem copyMap_id (x : E) (s : EnrichedJoin A B) (f : (x ⟶[V] x) ⟶ s ⟶[V] s) :
    eId V x ≫ copyMap x x s s f = eId V (copy x s) := by
  cases s <;> exact Category.comp_id _

private theorem copyMap_comp (x y z : E) (s t u : EnrichedJoin A B)
    (f : (x ⟶[V] y) ⟶ s ⟶[V] t) (g : (y ⟶[V] z) ⟶ t ⟶[V] u)
    (k : (x ⟶[V] z) ⟶ s ⟶[V] u) :
    eComp V x y z ≫ copyMap x z s u k =
      (copyMap x y s t f ⊗ₘ copyMap y z t u g) ≫ eComp V (copy x s) (copy y t) (copy z u) := by
  cases s <;> cases t <;> cases u
  all_goals first
    | exact (EnrichedFunctor.id V E).map_comp x y z
    | exact isTerminalTensorUnit.hom_ext _ _
    | exact (IsInitial.ofStrict (fst _ _ ≫ f) initialIsInitial).hom_ext _ _
    | exact (IsInitial.ofStrict (snd _ _ ≫ g) initialIsInitial).hom_ext _ _

private def double (p : EnrichedFunctor V E (EnrichedJoin A B)) :
    EnrichedFunctor V E (EnrichedJoin E E) where
  obj x := copy x (p.obj x)
  map x y := copyMap x y _ _ (p.map x y)
  map_id x := copyMap_id x _ (p.map x x)
  map_comp x y z := copyMap_comp x y z _ _ _ (p.map x y) (p.map y z) (p.map x z)

variable (i : EnrichedFunctor V A E) (j : EnrichedFunctor V B E)
  (p : EnrichedFunctor V E (EnrichedJoin A B))
  (hl : i.comp V p = inclLeft V A B) (hr : j.comp V p = inclRight V A B)

include hl in
/-- The comparison remembers the object in the left block. -/
theorem comparison_obj_left (a : A) : p.obj (i.obj a) = left a :=
  congrArg (fun F : EnrichedFunctor V A (EnrichedJoin A B) ↦ F.obj a) hl

include hr in
/-- The comparison remembers the object in the right block. -/
theorem comparison_obj_right (b : B) : p.obj (j.obj b) = right b :=
  congrArg (fun F : EnrichedFunctor V B (EnrichedJoin A B) ↦ F.obj b) hr

/-- Reverse homs are initial by strictness applied to the comparison map. -/
def isInitial_of_comparison (hl : i.comp V p = inclLeft V A B)
    (hr : j.comp V p = inclRight V A B) (b : B) (a : A) : IsInitial (j.obj b ⟶[V] i.obj a) :=
  IsInitial.ofStrict (p.map _ _) (by
    rw [comparison_obj_right j p hr, comparison_obj_left i p hl]
    exact initialIsInitial)

private def side : EnrichedJoin A B → Bool
  | .left _ => false
  | .right _ => true

private theorem copyMap_of_same_side (x y : E) {s t : EnrichedJoin A B}
    (f : (x ⟶[V] y) ⟶ s ⟶[V] t) (h : side s = side t) :
    copyMap x y s t f = eqToHom (by cases s <;> cases t <;> first | rfl | contradiction) := by
  cases s <;> cases t <;> first | rfl | contradiction

include hl in
private theorem double_left : i.comp V (double p) = i.comp V (inclLeft V E E) := by
  refine EnrichedFunctor.ext V (fun a ↦ ?_) ?_
  · exact congrArg (copy (i.obj a)) (comparison_obj_left i p hl a)
  intro a a'
  have hs : side (p.obj (i.obj a)) = side (p.obj (i.obj a')) := by
    rw [comparison_obj_left i p hl, comparison_obj_left i p hl]
    rfl
  change (i.map a a' ≫ copyMap _ _ _ _ (p.map _ _)) ≫ eqToHom _ = i.map a a' ≫ 𝟙 _
  erw [copyMap_of_same_side _ _ _ hs, Category.assoc, eqToHom_trans, eqToHom_refl]

include hr in
private theorem double_right : j.comp V (double p) = j.comp V (inclRight V E E) := by
  refine EnrichedFunctor.ext V (fun b ↦ ?_) ?_
  · exact congrArg (copy (j.obj b)) (comparison_obj_right j p hr b)
  intro b b'
  have hs : side (p.obj (j.obj b)) = side (p.obj (j.obj b')) := by
    rw [comparison_obj_right j p hr, comparison_obj_right j p hr]
    rfl
  change (j.map b b' ≫ copyMap _ _ _ _ (p.map _ _)) ≫ eqToHom _ = j.map b b' ≫ 𝟙 _
  erw [copyMap_of_same_side _ _ _ hs, Category.assoc, eqToHom_trans, eqToHom_refl]

private theorem comp_mapPair {D : Type u₄} [EnrichedCategory V D] (f : EnrichedFunctor V D E) :
    f.comp V (p.comp V (mapPair V i j)) = (f.comp V p).comp V (mapPair V i j) := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro x y
  change (f.map x y ≫ p.map _ _ ≫ (mapPair V i j).map _ _) ≫ 𝟙 _ =
    (f.map x y ≫ p.map _ _) ≫ (mapPair V i j).map _ _
  rw [Category.comp_id, Category.assoc]

variable (h : ∃! F : EnrichedFunctor V E (EnrichedJoin E E),
  i.comp V F = i.comp V (inclLeft V E E) ∧ j.comp V F = j.comp V (inclRight V E E))

include hl hr h in
private theorem double_eq : double p = p.comp V (mapPair V i j) := by
  apply h.unique ⟨double_left i p hl, double_right j p hr⟩
  constructor
  · rw [comp_mapPair, hl, inclLeft_comp_mapPair]
  · rw [comp_mapPair, hr, inclRight_comp_mapPair]

/-- The two inclusions identify the objects of E with the disjoint sum.
The inverse reads the actual left or right label of the comparison. -/
@[expose] def objectEquivOfComparison (hl : i.comp V p = inclLeft V A B)
    (hr : j.comp V p = inclRight V A B)
    (h : ∃! F : EnrichedFunctor V E (EnrichedJoin E E),
      i.comp V F = i.comp V (inclLeft V E E) ∧ j.comp V F = j.comp V (inclRight V E E)) :
    A ⊕ B ≃ E where
  toFun := Sum.elim i.obj j.obj
  invFun x := match p.obj x with
    | .left a => .inl a
    | .right b => .inr b
  left_inv := by
    rintro (a | b)
    · simp only [Sum.elim_inl, comparison_obj_left i p hl]
    · simp only [Sum.elim_inr, comparison_obj_right j p hr]
  right_inv x := by
    have hx := congrArg (fun F : EnrichedFunctor V E (EnrichedJoin E E) ↦ F.obj x)
      (double_eq i j p hl hr h)
    change copy x (p.obj x) = (mapPair V i j).obj (p.obj x) at hx
    dsimp only
    cases he : p.obj x with
    | left a =>
      rw [he] at hx
      exact left.inj hx.symm
    | right b =>
      rw [he] at hx
      exact right.inj hx.symm

private theorem isIso_first {C : Type w} [Category.{v} C] {X Y Z W : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ W)
    (hfg : IsIso (f ≫ g)) (hgk : IsIso (g ≫ k)) : IsIso f := by
  have : Mono g := mono_of_mono g k
  have : IsSplitEpi g := IsSplitEpi.mk' ⟨inv (f ≫ g) ≫ f, by
    rw [Category.assoc, IsIso.inv_hom_id]⟩
  have : IsIso g := isIso_of_mono_of_isSplitEpi g
  exact IsIso.of_isIso_comp_right f g

include hl hr h in
private theorem isIso_composite (x y : E) (hs : side (p.obj x) = side (p.obj y)) :
    IsIso (p.map x y ≫ (mapPair V i j).map (p.obj x) (p.obj y)) := by
  change IsIso ((p.comp V (mapPair V i j)).map x y)
  rw [← double_eq i j p hl hr h]
  change IsIso (copyMap x y _ _ (p.map x y))
  rw [copyMap_of_same_side _ _ _ hs]
  infer_instance

include hl hr h in
/-- Each inclusion induces isomorphisms on all its hom objects. The
comparison and the unique extension into the double join suffice, with no
assumption on the forward homs of E. -/
theorem fullOfComparison :
    (∀ a a', IsIso (i.map a a')) ∧ (∀ b b', IsIso (j.map b b')) := by
  constructor
  · intro a a'
    refine isIso_first _ _ _ ?_ (isIso_composite i j p hl hr h (i.obj a) (i.obj a') ?_)
    · change IsIso ((i.comp V p).map a a')
      rw [hl]
      exact (presentation V A B).left a a'
    · rw [comparison_obj_left i p hl, comparison_obj_left i p hl]
      rfl
  · intro b b'
    refine isIso_first _ _ _ ?_ (isIso_composite i j p hl hr h (j.obj b) (j.obj b') ?_)
    · change IsIso ((j.comp V p).map b b')
      rw [hr]
      exact (presentation V A B).right b b'
    · rw [comparison_obj_right j p hr, comparison_obj_right j p hr]
      rfl

end

end LeanFormalizations.Quasicategories.EnrichedJoin
