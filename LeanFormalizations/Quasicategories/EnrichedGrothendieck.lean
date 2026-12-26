module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Enriched.EnrichedCat
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# The unlocalized enriched Grothendieck construction

For a strict diagram of enriched categories over a preorder, an ordered Hom is computed
in the target fibre. We compare it with the Homs in all higher fibres by pushing both
endpoints forward. The object equalities used in these comparisons need not be definitional.

Source: [HTT, Definition A.3.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=913).
-/

@[expose] public section

universe w v u r

open CategoryTheory MonoidalCategory Limits

namespace LeanFormalizations.Quasicategories.EnrichedGrothendieck

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] (R : Type r) [Preorder R]

/-- A strict diagram, written in terms of inequalities and honest enriched functor equalities. -/
structure Diagram where
  fibre : R → EnrichedCat.{w,v,u} V
  transition {a b : R} : a ≤ b → EnrichedFunctor V (fibre a) (fibre b)
  transition_id (a : R) : transition (le_refl a) = EnrichedFunctor.id V (fibre a)
  transition_comp {a b c : R} (i : a ≤ b) (j : b ≤ c) :
    (transition i).comp V (transition j) = transition (i.trans j)

variable {V R}

/-- Read a strict functor using the ordinary category structure with Mathlib's enriched
functors, identities and composition. This adapter installs no category instance. -/
def Diagram.ofFunctor (K : Category (EnrichedCat.{w,v,u} V))
    (same : K.toCategoryStruct = EnrichedCat.bicategory.toCategoryStruct)
    (P : @Functor R _ (EnrichedCat V) K) : Diagram V R := by
  cases K with
  | @mk cs idc cid ass =>
    cases same
    letI : Category (EnrichedCat.{w,v,u} V) :=
      { toCategoryStruct := _, id_comp := @idc, comp_id := @cid, assoc := @ass }
    exact {
      fibre := P.obj
      transition := fun i ↦ P.map (homOfLE i)
      transition_id := fun a ↦ P.map_id a
      transition_comp := fun i j ↦ (P.map_comp (homOfLE i) (homOfLE j)).symm }

section Transport

variable {A B C : Type*} [EnrichedCategory V A] [EnrichedCategory V B] [EnrichedCategory V C]

/-- The map on a Hom with both image endpoints identified by equality. -/
def mapTo (F : EnrichedFunctor V A B) {x y : A} {s t : B} (hx : F.obj x = s) (hy : F.obj y = t) :
    (x ⟶[V] y) ⟶ s ⟶[V] t := F.map x y ≫ eqToHom (by rw [hx, hy])

private lemma mapTo_comp {F : EnrichedFunctor V A B} {G : EnrichedFunctor V B C}
    {H : EnrichedFunctor V A C} (e : F.comp V G = H)
    {x y : A} {s t : B} {p q : C} (hs : F.obj x = s) (ht : F.obj y = t)
    (hp : G.obj s = p) (hq : G.obj t = q) (hx : H.obj x = p) (hy : H.obj y = q) :
    mapTo F hs ht ≫ mapTo G hp hq = mapTo H hx hy := by
  subst H; cases hs; cases ht; cases hp; cases hq
  simp only [mapTo, EnrichedFunctor.comp_map, eqToHom_refl, Category.comp_id]
  exact (Category.comp_id _).symm

private lemma mapTo_id {F : EnrichedFunctor V A A} (e : F = EnrichedFunctor.id V A)
    {x y : A} (hx : F.obj x = x) (hy : F.obj y = y) : mapTo F hx hy = 𝟙 _ := by
  subst F; exact Category.comp_id _

private lemma mapTo_eId (F : EnrichedFunctor V A B) {x : A} {s : B} (h : F.obj x = s) :
    eId V x ≫ mapTo F h h = eId V s := by cases h; simp [mapTo]

private lemma mapTo_eComp (F : EnrichedFunctor V A B) {x y z : A} {s t p : B}
    (hs : F.obj x = s) (ht : F.obj y = t) (hp : F.obj z = p) :
    eComp V x y z ≫ mapTo F hs hp = (mapTo F hs ht ⊗ₘ mapTo F ht hp) ≫ eComp V s t p := by
  cases hs; cases ht; cases hp; simp [mapTo]

private theorem split_left {A B C D E : V} (f : A ⟶ B) (g : B ⟶ C) (h : D ⟶ E) :
    (f ≫ g) ⊗ₘ h = (f ⊗ₘ h) ≫ g ▷ E := by simp [← tensorHom_id]

private theorem split_right {A B C D E : V} (f : A ⟶ B) (g : C ⟶ D) (h : D ⟶ E) :
    f ⊗ₘ (g ≫ h) = (f ⊗ₘ g) ≫ B ◁ h := by simp [← id_tensorHom]

end Transport

namespace Diagram

variable (P : Diagram.{w,v,u} V R)

/-- An object of the total is a rank and an object in its fibre. -/
structure Total where
  rank : R
  obj : P.fibre rank

variable {P}

/-- The image of an object at any chosen upper bound. -/
def Total.atRank (X : P.Total) {c : R} (i : X.rank ≤ c) : P.fibre c := (P.transition i).obj X.obj

theorem Total.atRank_self (X : P.Total) : X.atRank (le_refl _) = X.obj :=
  congrArg (fun F ↦ F.obj X.obj) (P.transition_id X.rank)

theorem Total.atRank_trans (X : P.Total) {b c : R} (i : X.rank ≤ b) (j : b ≤ c) :
    (P.transition j).obj (X.atRank i) = X.atRank (i.trans j) :=
  congrArg (fun F ↦ F.obj X.obj) (P.transition_comp i j)

variable (P)

/-- Push the Hom of two objects already viewed at `b` into a higher fibre. -/
def advance (X Y : P.Total) {b c : R} (i : X.rank ≤ b) (j : Y.rank ≤ b) (k : b ≤ c) :
    (X.atRank i ⟶[V] Y.atRank j) ⟶ (X.atRank (i.trans k) ⟶[V] Y.atRank (j.trans k)) :=
  mapTo (P.transition k) (X.atRank_trans i k) (Y.atRank_trans j k)

private theorem advance_id (X Y : P.Total) {c : R} (i : X.rank ≤ c) (j : Y.rank ≤ c) :
    P.advance X Y i j (le_refl c) = 𝟙 _ :=
  mapTo_id (P.transition_id c) _ _

private theorem advance_comp (X Y : P.Total) {b c d : R} (i : X.rank ≤ b) (j : Y.rank ≤ b)
    (k : b ≤ c) (l : c ≤ d) :
    P.advance X Y i j k ≫ P.advance X Y (i.trans k) (j.trans k) l = P.advance X Y i j (k.trans l) :=
  mapTo_comp (P.transition_comp k l) _ _ _ _ _ _

variable [HasInitial V]

/-- The target-fibre Hom on ordered pairs, and the initial object otherwise. -/
noncomputable def hom (X Y : P.Total) : V := by
  classical exact if i : X.rank ≤ Y.rank then X.atRank i ⟶[V] Y.obj else ⊥_ V

/-- The identification with the literal Hom in the target fibre. -/
noncomputable def targetIso (X Y : P.Total) (i : X.rank ≤ Y.rank) : P.hom X Y ≅ (X.atRank i ⟶[V] Y.obj) :=
  eqToIso (by classical simp [hom, i])

/-- The reverse or incomparable Hom is initial as an object of the base. -/
noncomputable def initialHom (X Y : P.Total) (i : ¬ X.rank ≤ Y.rank) : IsInitial (P.hom X Y) :=
  initialIsInitial.ofIso (eqToIso (by classical simp [hom, i]))

/-- The endpoint comparison with both objects viewed at the target rank. -/
noncomputable def endIso (X Y : P.Total) (i : X.rank ≤ Y.rank) :
    P.hom X Y ≅ (X.atRank i ⟶[V] Y.atRank (le_refl _)) :=
  P.targetIso X Y i ≪≫ eqToIso (by rw [Y.atRank_self])

/-- The actual Hom map to any common upper fibre, including on off-order pairs. -/
noncomputable def projectHom (X Y : P.Total) {c : R} (i : X.rank ≤ c) (j : Y.rank ≤ c) :
    P.hom X Y ⟶ X.atRank i ⟶[V] Y.atRank j := by
  classical exact if h : X.rank ≤ Y.rank then
    (P.endIso X Y h).hom ≫ P.advance X Y h (le_refl _) j else (P.initialHom X Y h).to _

theorem projectHom_end (X Y : P.Total) (i : X.rank ≤ Y.rank) :
    P.projectHom X Y i (le_refl _) = (P.endIso X Y i).hom := by
  simp [projectHom, i, advance_id]

theorem projectHom_advance (X Y : P.Total) {b c : R} (i : X.rank ≤ b) (j : Y.rank ≤ b)
    (k : b ≤ c) : P.projectHom X Y i j ≫ P.advance X Y i j k =
      P.projectHom X Y (i.trans k) (j.trans k) := by
  classical
  by_cases h : X.rank ≤ Y.rank
  · simp only [projectHom, dite_eq_left h, Category.assoc, advance_comp]
  · exact (P.initialHom X Y h).hom_ext _ _

/-- Identity at the object's own rank, reflected along the endpoint comparison. -/
noncomputable def identity (X : P.Total) : 𝟙_ V ⟶ P.hom X X :=
  eId V (X.atRank (le_refl _)) ≫ (P.endIso X X (le_refl _)).inv

theorem identity_project (X : P.Total) {c : R} (i : X.rank ≤ c) :
    P.identity X ≫ P.projectHom X X i i = eId V (X.atRank i) := by
  rw [← P.projectHom_advance X X (le_refl _) (le_refl _) i, projectHom_end]
  simpa only [identity, advance, Category.assoc, Iso.inv_hom_id_assoc] using
    mapTo_eId (P.transition i) (X.atRank_trans (le_refl _) i)

private theorem end_ext {X Y : P.Total} (i : X.rank ≤ Y.rank) {A : V} {f g : A ⟶ P.hom X Y}
    (h : f ≫ P.projectHom X Y i (le_refl _) = g ≫ P.projectHom X Y i (le_refl _)) : f = g := by
  rw [projectHom_end] at h
  exact (cancel_mono _).mp h

variable [∀ A : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft A)]
  [∀ A : V, PreservesColimit (Functor.empty.{0} V) (tensorRight A)]

/-- Tensor an initial left factor with any right factor. -/
noncomputable def tensorInitialLeft {A : V} (h : IsInitial A) (B : V) : IsInitial (A ⊗ B) :=
  h.isInitialObj (tensorRight B) A

/-- Tensor an arbitrary left factor with an initial right factor. -/
noncomputable def tensorInitialRight (A : V) {B : V} (h : IsInitial B) : IsInitial (A ⊗ B) :=
  h.isInitialObj (tensorLeft A) B

/-- Compose at the last rank, where the outgoing endpoint comparison is invertible.
If either input is off-order the tensor source is initial. -/
noncomputable def composition (X Y Z : P.Total) : P.hom X Y ⊗ P.hom Y Z ⟶ P.hom X Z := by
  classical
  exact if i : X.rank ≤ Y.rank then
    if j : Y.rank ≤ Z.rank then
      (P.projectHom X Y (i.trans j) j ⊗ₘ P.projectHom Y Z j (le_refl _)) ≫
        eComp V _ _ _ ≫ (P.endIso X Z (i.trans j)).inv
    else (tensorInitialRight _ (P.initialHom Y Z j)).to _
  else (tensorInitialLeft (P.initialHom X Y i) _).to _

/-- Computing at a higher common bound preserves the specified composition. -/
theorem composition_project (X Y Z : P.Total) {c : R}
    (x : X.rank ≤ c) (y : Y.rank ≤ c) (z : Z.rank ≤ c) :
    P.composition X Y Z ≫ P.projectHom X Z x z =
      (P.projectHom X Y x y ⊗ₘ P.projectHom Y Z y z) ≫ eComp V _ _ _ := by
  classical
  by_cases i : X.rank ≤ Y.rank
  · by_cases j : Y.rank ≤ Z.rank
    · rw [← P.projectHom_advance X Z (i.trans j) (le_refl _) z, projectHom_end]
      simp only [composition, dite_eq_left i, dite_eq_left j, Category.assoc, Iso.inv_hom_id_assoc]
      rw [show eComp V _ _ _ ≫ P.advance X Z (i.trans j) (le_refl _) z =
          (P.advance X Y (i.trans j) j z ⊗ₘ P.advance Y Z j (le_refl _) z) ≫ eComp V _ _ _ from
        mapTo_eComp (P.transition z) (X.atRank_trans (i.trans j) z) (Y.atRank_trans j z)
          (Z.atRank_trans (le_refl _) z), tensorHom_comp_tensorHom_assoc,
          projectHom_advance, projectHom_advance]
    · exact (tensorInitialRight _ (P.initialHom Y Z j)).hom_ext _ _
  · exact (tensorInitialLeft (P.initialHom X Y i) _).hom_ext _ _

theorem left_unit (X Y : P.Total) : (λ_ _).inv ≫ P.identity X ▷ _ ≫ P.composition X X Y =
    𝟙 (P.hom X Y) := by
  by_cases i : X.rank ≤ Y.rank
  · apply P.end_ext i
    simp only [Category.assoc, composition_project P X X Y i i (le_refl _), Category.id_comp,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, identity_project]
    rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]
  · exact (P.initialHom X Y i).hom_ext _ _

theorem right_unit (X Y : P.Total) : (ρ_ _).inv ≫ _ ◁ P.identity Y ≫ P.composition X Y Y =
    𝟙 (P.hom X Y) := by
  by_cases i : X.rank ≤ Y.rank
  · apply P.end_ext i
    simp only [Category.assoc, composition_project P X Y Y i (le_refl _) (le_refl _), Category.id_comp,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, identity_project]
    rw [tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]
  · exact (P.initialHom X Y i).hom_ext _ _

theorem associative (W X Y Z : P.Total) :
    (α_ _ _ _).inv ≫ P.composition W X Y ▷ _ ≫ P.composition W Y Z =
      _ ◁ P.composition X Y Z ≫ P.composition W X Z := by
  by_cases i : W.rank ≤ X.rank
  · by_cases j : X.rank ≤ Y.rank
    · by_cases k : Y.rank ≤ Z.rank
      · apply P.end_ext ((i.trans j).trans k)
        simp only [Category.assoc, P.composition_project W Y Z ((i.trans j).trans k) k (le_refl _),
          P.composition_project W X Z ((i.trans j).trans k) (j.trans k) (le_refl _),
          ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          P.composition_project W X Y ((i.trans j).trans k) (j.trans k) k,
          P.composition_project X Y Z (j.trans k) k (le_refl _)]
        rw [split_left, split_right, Category.assoc, Category.assoc,
          ← associator_inv_naturality_assoc, e_assoc]
      · exact (tensorInitialRight _ (tensorInitialRight _ (P.initialHom Y Z k))).hom_ext _ _
    · exact (tensorInitialRight _ (tensorInitialLeft (P.initialHom X Y j) _)).hom_ext _ _
  · exact (tensorInitialLeft (P.initialHom W X i) _).hom_ext _ _

/-- The actual enrichment of the unlocalized Grothendieck construction. -/
noncomputable instance : EnrichedCategory V P.Total where
  Hom := P.hom
  id := P.identity
  comp := P.composition
  id_comp := P.left_unit
  comp_id := P.right_unit
  assoc := P.associative

end Diagram

end LeanFormalizations.Quasicategories.EnrichedGrothendieck
