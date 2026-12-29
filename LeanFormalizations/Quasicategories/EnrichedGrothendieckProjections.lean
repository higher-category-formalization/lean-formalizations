module

public import LeanFormalizations.Quasicategories.EnrichedGrothendieck

/-!
# Lower projections and transition elements

In [HTT A.3.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=913), the mark
from an object to its image is classified by the identity in the target fibre. The
lower projections below act on the original Homs, before any localization.
-/

@[expose] public section

universe w v u r

open CategoryTheory MonoidalCategory Limits

namespace LeanFormalizations.Quasicategories.EnrichedGrothendieck.Diagram

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] {R : Type r} [Preorder R]

private theorem recast_target {A B : Type*} [EnrichedCategory V A] [EnrichedCategory V B]
    (F : EnrichedFunctor V A B) {x y y' : A} (e : y' = y) {s t : B}
    (i : F.obj x = s) (j : F.obj y' = t) (j' : F.obj y = t) :
    eqToHom (show (x ⟶[V] y) = (x ⟶[V] y') by rw [e]) ≫ mapTo F i j = mapTo F i j' := by
  cases e; exact Category.id_comp _

private theorem transport_left_unit {D : Type*} [EnrichedCategory V D] {s t z : D}
    (h : t = s) {A : V} (q : A ⟶ t ⟶[V] z) :
    (λ_ A).inv ≫ ((eId V t ≫ eqToHom (congrArg (fun a ↦ a ⟶[V] t) h)) ⊗ₘ q) ≫
      eComp V s t z = q ≫ eqToHom (congrArg (fun a ↦ a ⟶[V] z) h) := by
  cases h
  simp only [eqToHom_refl, Category.comp_id]
  rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]

variable (P : Diagram.{w,v,u} V R) [HasInitial V]

/-- On an ordered pair the projection applies the transition functor to the literal target-fibre
Hom, then transports the source endpoint by the diagram's composition law. -/
theorem projectHom_target (X Y : P.Total) (i : X.rank ≤ Y.rank) {c : R} (j : Y.rank ≤ c) :
    P.projectHom X Y (i.trans j) j =
      (P.targetIso X Y i).hom ≫ mapTo (P.transition j) (X.atRank_trans i j) (rfl : _ = Y.atRank j) := by
  classical
  simp only [projectHom, dite_eq_left i, endIso, Iso.trans_hom, Category.assoc, advance,
    eqToIso.hom]
  rw [recast_target (P.transition j) Y.atRank_self _ _ (rfl : _ = Y.atRank j)]

/-- The specified target of the transition element is the literal image in the higher fibre. -/
def image (X : P.Total) {b : R} (i : X.rank ≤ b) : P.Total := ⟨b, X.atRank i⟩

/-- The identity-classified transition element of `W(p)`. -/
noncomputable def mark (X : P.Total) {b : R} (i : X.rank ≤ b) :
    𝟙_ V ⟶ P.hom X (P.image X i) := eId V (X.atRank i) ≫ (P.targetIso X (P.image X i) i).inv

set_option backward.isDefEq.respectTransparency false in
theorem mark_target (X : P.Total) {b : R} (i : X.rank ≤ b) :
    P.mark X i ≫ (P.targetIso X (P.image X i) i).hom = eId V (X.atRank i) := by
  rw [mark, Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The actual projected mark in every higher fibre is an identity with transported source. -/
theorem mark_project (X : P.Total) {b c : R} (i : X.rank ≤ b) (j : b ≤ c) :
    P.mark X i ≫ P.projectHom X (P.image X i) (i.trans j) j =
      eId V ((P.image X i).atRank j) ≫ eqToHom
        (congrArg (fun s ↦ s ⟶[V] (P.image X i).atRank j) (X.atRank_trans i j)) := by
  rw [P.projectHom_target X (P.image X i) i j, ← Category.assoc, mark_target]
  exact (P.transition j).map_id_assoc (X.atRank i) _

variable [∀ A : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft A)]
  [∀ A : V, PreservesColimit (Functor.empty.{0} V) (tensorRight A)]

/-- The full lower part of the original total at `b`. -/
def Lower (b : R) := {X : P.Total // X.rank ≤ b}

noncomputable instance (b : R) : EnrichedCategory V (P.Lower b) where
  Hom X Y := P.hom X.val Y.val
  id X := P.identity X.val
  comp X Y Z := P.composition X.val Y.val Z.val
  id_comp X Y := P.left_unit X.val Y.val
  comp_id X Y := P.right_unit X.val Y.val
  assoc W X Y Z := P.associative W.val X.val Y.val Z.val

/-- Raise the bound, leaving each object and enriched Hom in the full subcategory unchanged. -/
noncomputable def inclusion {b c : R} (j : b ≤ c) : EnrichedFunctor V (P.Lower b) (P.Lower c) where
  obj X := ⟨X.val, X.property.trans j⟩
  map _ _ := 𝟙 _
  map_id X := Category.comp_id _
  map_comp X Y Z := by simp; rfl

/-- The projection to the upper fibre acts by the original transition on each object. -/
noncomputable def projection (b : R) : EnrichedFunctor V (P.Lower b) (P.fibre b) where
  obj X := X.val.atRank X.property
  map X Y := P.projectHom X.val Y.val X.property Y.property
  map_id X := P.identity_project X.val X.property
  map_comp X Y Z := P.composition_project X.val Y.val Z.val X.property Y.property Z.property

/-- Raising the bound before projection agrees strictly with projecting and then transitioning. -/
theorem projection_natural {b c : R} (j : b ≤ c) :
    (P.projection b).comp V (P.transition j) = (P.inclusion j).comp V (P.projection c) := by
  refine EnrichedFunctor.ext V (fun X ↦ X.val.atRank_trans X.property j) fun X Y ↦ ?_
  change (P.projectHom _ _ _ _ ≫ (P.transition j).map _ _) ≫ eqToHom _ = 𝟙 _ ≫ P.projectHom _ _ _ _
  rw [Category.id_comp, Category.assoc]
  exact P.projectHom_advance X.val Y.val X.property Y.property j

/-- On the original lower mark, not just its connected component, `π` gives an identity. -/
theorem projection_mark (X : P.Total) {b c : R} (i : X.rank ≤ b) (j : b ≤ c) :
    P.mark X i ≫ (P.projection c).map ⟨X, i.trans j⟩ ⟨P.image X i, j⟩ =
      eId V ((P.image X i).atRank j) ≫ eqToHom
        (congrArg (fun s ↦ s ⟶[V] (P.image X i).atRank j) (X.atRank_trans i j)) :=
  P.mark_project X i j

/-- Precompose an actual total Hom by the specified transition element. -/
noncomputable def markPrecomp (X : P.Total) {b : R} (i : X.rank ≤ b) (Z : P.Total) :
    P.hom (P.image X i) Z ⟶ P.hom X Z :=
  (λ_ _).inv ≫ P.mark X i ▷ _ ≫ P.composition X (P.image X i) Z

/-- Projecting after precomposition by the mark merely transports the source endpoint. -/
theorem markPrecomp_project (X Z : P.Total) {b c : R} (i : X.rank ≤ b) (j : b ≤ c) (z : Z.rank ≤ c) :
    P.markPrecomp X i Z ≫ P.projectHom X Z (i.trans j) z =
      P.projectHom (P.image X i) Z j z ≫ eqToHom
        (congrArg (fun s ↦ s ⟶[V] Z.atRank z) (X.atRank_trans i j)) := by
  simp only [markPrecomp, Category.assoc, P.composition_project X (P.image X i) Z (i.trans j) j z,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, mark_project]
  exact transport_left_unit (X.atRank_trans i j) _

set_option backward.isDefEq.respectTransparency false in
/-- Into an object of the endpoint fibre, precomposition identifies the two original total
Homs by the identity of `Hom(Pᵢ X, y)`, after the strict identity transition on `Pᵢ X`. -/
theorem markPrecomp_target (X : P.Total) {b : R} (i : X.rank ≤ b) (y : P.fibre b) :
    P.markPrecomp X i ⟨b, y⟩ ≫ (P.targetIso X ⟨b, y⟩ i).hom =
      (P.targetIso (P.image X i) ⟨b, y⟩ (le_refl b)).hom ≫ eqToHom
        (congrArg (fun s ↦ s ⟶[V] y) (P.image X i).atRank_self) := by
  have h := P.markPrecomp_project X ⟨b, y⟩ i (le_refl _) (le_refl _)
  rw [projectHom_end, projectHom_end] at h
  simp only [endIso, Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans] at h
  rw [← cancel_mono (eqToHom (congrArg (fun t ↦ X.atRank i ⟶[V] t)
    (Total.atRank_self (⟨b,y⟩ : P.Total)).symm))]
  simpa only [Category.assoc, eqToHom_trans] using h

/-- If the target rank lies above `b`, precomposition by the transition from `X` to its
image at `b` is invertible on Hom objects. Both sides are evaluated at the target rank. -/
noncomputable def markPrecompIso (X Z : P.Total) {b : R} (i : X.rank ≤ b) (j : b ≤ Z.rank) :
    P.hom (P.image X i) Z ≅ P.hom X Z :=
  P.endIso (P.image X i) Z j ≪≫ eqToIso
      (congrArg (fun s ↦ s ⟶[V] Z.atRank (le_refl _)) (X.atRank_trans i j)) ≪≫
    (P.endIso X Z (i.trans j)).symm

set_option backward.isDefEq.respectTransparency false in
theorem markPrecompIso_hom (X Z : P.Total) {b : R} (i : X.rank ≤ b) (j : b ≤ Z.rank) :
    (P.markPrecompIso X Z i j).hom = P.markPrecomp X i Z := by
  apply (cancel_mono (P.endIso X Z (i.trans j)).hom).mp
  have h := P.markPrecomp_project X Z i j (le_refl _)
  rw [P.projectHom_end X Z (i.trans j), P.projectHom_end (P.image X i) Z j] at h
  simpa only [markPrecompIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id] using h.symm

end LeanFormalizations.Quasicategories.EnrichedGrothendieck.Diagram
