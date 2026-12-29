module

public import RiehlVerity.InfinityCosmos.RightRepresentationSection
public import RiehlVerity.InfinityCosmos.FiberedBaseChange
public import RiehlVerity.InfinityCosmos.CommaMap
public import RiehlVerity.InfinityCosmos.InitialElementCriterion

/-!
# The identity section after base change

[Elements Example 3.6.12, p. 96](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=110).
Identify the actual pullback of the right representation with the right
representation of the composite. Conjugate the reindexed adjunction by
the two pullback isomorphisms and track the section through the interval
cotensor. This keeps the chosen section despite weak comma induction.

Mathlib [pullback pasting](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean)
and [pullback isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison),
[whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean)
by Yuma Mizuno (copyright 2021),
[adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno), and
[arrow equality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean)
by Markus Himmel (copyright 2020). Apache-2.0, see
`LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Enriched Limits Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.RightRepresentationFiber

open HomotopyTwoCategory

noncomputable section

private theorem prod_square {L : Type*} [Category* L] [HasTerminal L] [HasBinaryProducts L]
    {T A : L} (a : T ⟶ A) (B : L) :
    IsPullback (prod.map a (𝟙 B)) prod.fst prod.fst a := by
  refine IsPullback.of_right ?_ (prod.map_fst _ _) (IsPullback.of_hasBinaryProduct' A B).flip
  rw [prod.map_snd, Category.comp_id, terminal.comp_from]
  exact (IsPullback.of_hasBinaryProduct' T B).flip

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {T A B : D}
    (K : InfinityCosmos D) (f : A ⟶ B) (a : T ⟶ A)

local notation "P" => comma K (𝟙 B) f
local notation "Q" => comma K (𝟙 B) (a ≫ f)
local notation "p" => commaP1 K (𝟙 B) f
local notation "q" => commaP1 K (𝟙 B) (a ≫ f)

/-- The functor remembering the same arrow with its parameter mapped along a. -/
def comparison : Q ⟶ P :=
  commaMap K (𝟙 B) (a ≫ f) (𝟙 B) f a (𝟙 B) (𝟙 B) (Category.comp_id _) rfl

theorem comparison_interval :
    comparison K f a ≫ commaToInterval K (𝟙 B) f = commaToInterval K (𝟙 B) (a ≫ f) := by
  rw [comparison, commaMap_toInterval, SimplicialCotensor.postcompose_id, Category.comp_id]

theorem comparison_domain :
    comparison K f a ≫ commaP0 K (𝟙 B) f = commaP0 K (𝟙 B) (a ≫ f) := by
  rw [comparison, commaMap_p0, Category.comp_id]

/-- The square of Example 3.6.12, for any change of parameter. -/
theorem isPullback : IsPullback (comparison K f a) q p a := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  let : HasConicalTerminal SSet.{v} D := K.terminal
  have h : IsPullback (comparison K f a) (commaProjection K (𝟙 B) (a ≫ f))
      (commaProjection K (𝟙 B) f) (prod.map a (𝟙 B)) := by
    refine IsPullback.of_right ?_ (commaMap_projection K _ _ _ _ _ _ _ _ _)
      (comma_isPullback K (𝟙 B) f).flip
    rw [comparison_interval, prod.map_map, Category.id_comp]
    exact (comma_isPullback K (𝟙 B) (a ≫ f)).flip
  have j := h.paste_vert (prod_square a B)
  rw [commaProjection_eq_prod_lift, commaProjection_eq_prod_lift, prod.lift_fst,
    prod.lift_fst] at j
  exact j

open Slice

local notation "S" => rightRepresentationOver K f
local notation "I" => Slice.identity K A
local notation "R" => underlyingFunctor (reindex K a)

/-- Canonical identification with the chosen enriched base change. -/
def fiberIso : Q ≅ (reindexObj K a S).left :=
  (isPullback K f a).isoIsPullback _ _ (reindex_isPullback K a S)

theorem fiberIso_fst :
    (fiberIso K f a).hom ≫ reindexFst K a S = comparison K f a :=
  (isPullback K f a).isoIsPullback_hom_fst _ _ (reindex_isPullback K a S)

theorem fiberIso_snd :
    (fiberIso K f a).hom ≫ (reindexObj K a S).projection = q :=
  (isPullback K f a).isoIsPullback_hom_snd _ _ (reindex_isPullback K a S)

omit [SimplicialCategory D] in
private theorem base_square : IsPullback a (𝟙 T) (𝟙 A) a :=
  IsPullback.of_vert_isIso ⟨by simp⟩

/-- Identification of the pullback of the identity projection. -/
def baseIso : T ≅ (reindexObj K a I).left :=
  (base_square a).isoIsPullback _ _ (reindex_isPullback K a I)

theorem baseIso_fst : (baseIso K a).hom ≫ reindexFst K a I = a :=
  (base_square a).isoIsPullback_hom_fst _ _ (reindex_isPullback K a I)

theorem baseIso_inv : (baseIso K a).inv = (reindexObj K a I).projection := by
  unfold baseIso
  simpa only [Category.comp_id] using
    (base_square a).isoIsPullback_inv_snd _ _ (reindex_isPullback K a I)

/-- The point obtained from the given section by enriched base change. -/
def point (r : I ⟶ S) : T ⟶ Q :=
  (baseIso K a).hom ≫ ((R).map r).left ≫ (fiberIso K f a).inv

theorem point_comparison (r : I ⟶ S) :
    point K f a r ≫ comparison K f a = a ≫ r.left := by
  erw [point, ← fiberIso_fst, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    reindex_left, ← Category.assoc, baseIso_fst]
  rfl

theorem point_projection (r : I ⟶ S) : point K f a r ≫ q = 𝟙 T := by
  erw [point, ← fiberIso_snd, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  have h : ((R).map r).left ≫ (reindexObj K a S).projection =
      (reindexObj K a I).projection := Slice.triangle _
  erw [h, ← baseIso_inv, Iso.hom_inv_id]

private def isoAdjunction {X Y : D} (e : X ≅ Y) : ofHom e.hom ⊣ ofHom e.inv :=
  (Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso (show 𝟙 (of X) = ofHom e.hom ≫ ofHom e.inv from e.hom_inv_id.symm))
    (eqToIso (show ofHom e.inv ≫ ofHom e.hom = 𝟙 (of Y) from e.inv_hom_id))).adj

private theorem projection_eq :
    (fiberIso K f a).hom ≫ ((R).map (S).toIdentity).left ≫ (baseIso K a).inv = q := by
  have h : ((R).map (S).toIdentity).left ≫ (reindexObj K a I).projection =
      (reindexObj K a S).projection := Slice.triangle _
  erw [baseIso_inv, h, fiberIso_snd]

/-- Reindex the specified adjunction and transport it to the actual comma
object and the parameter. The right adjoint is the point just constructed. -/
theorem adjunction (r : I ⟶ S) (b : ofHom (S).toIdentity ⊣ ofHom r) :
    Nonempty (ofHom q ⊣ ofHom (point K f a r)) := by
  let c := reindexAdjunction K a b
  let d := (forgetSlice K T).mapAdjunction ((comparisonTwoFunctor K T).mapAdjunction c)
  let e := ((isoAdjunction (fiberIso K f a)).comp d).comp (isoAdjunction (baseIso K a).symm)
  have l : (ofHom (fiberIso K f a).hom ≫ ofHom ((R).map (S).toIdentity).left) ≫
      ofHom (baseIso K a).inv = ofHom q := by
    rw [Strict.assoc]
    exact congrArg ofHom (projection_eq K f a)
  rw [← l]
  exact ⟨e⟩

private theorem assoc_cell {L : Type*} [Bicategory L] [Bicategory.Strict L] {X Y Z W : L}
    (x : X ⟶ Y) (y : Y ⟶ Z) {u v : Z ⟶ W} (β : u ⟶ v) :
    Arrow.mk ((x ≫ y) ◁ β) = Arrow.mk (x ◁ (y ◁ β)) := by
  simp only [comp_whiskerLeft, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]

private theorem interval_cell (x : T ⟶ P) :
    Arrow.mk (ofHom x ◁ rightRepresentationCell K f) =
      Arrow.mk (ofHom (x ≫ commaToInterval K (𝟙 B) f) ◁ K.genericArrow B) := by
  calc
    _ = Arrow.mk (ofHom x ◁ commaCell K (𝟙 B) f) := by
      erw [rightRepresentationCell, Strict.rightUnitor_eqToIso, eqToIso.inv,
        whiskerLeft_comp, whiskerLeft_eqToHom, Arrow.arrow_mk_eqToHom_comp]
      rfl
    _ = Arrow.mk (ofHom x ◁ (ofHom (commaToInterval K (𝟙 B) f) ◁ K.genericArrow B)) :=
      congrArg (Bicategory.precomp (of B) (ofHom x)).mapArrow.obj
        (commaCell_eq_whiskerLeft_genericArrow K (𝟙 B) f)
    _ = _ := (assoc_cell (ofHom x) (ofHom (commaToInterval K (𝟙 B) f)) (K.genericArrow B)).symm

/-- The vertex is obtained by precomposing the original vertex. -/
theorem point_domain (r : I ⟶ S) :
    point K f a r ≫ commaP0 K (𝟙 B) (a ≫ f) = a ≫ r.left ≫ commaP0 K (𝟙 B) f := by
  rw [← comparison_domain, ← Category.assoc, point_comparison]
  erw [Category.assoc]
  rfl

/-- Base change of the chosen point retains its actual 2-cell. -/
theorem point_cell (r : I ⟶ S) :
    Arrow.mk (ofHom (point K f a r) ◁ rightRepresentationCell K (a ≫ f)) =
      Arrow.mk (ofHom a ◁ (ofHom r.left ◁ rightRepresentationCell K f)) := by
  have h : point K f a r ≫ commaToInterval K (𝟙 B) (a ≫ f) =
      (a ≫ r.left) ≫ commaToInterval K (𝟙 B) f := by
    rw [← comparison_interval, ← Category.assoc, point_comparison]
    rfl
  exact (interval_cell K (a ≫ f) (point K f a r)).trans
    ((congrArg (fun k : T ⟶ (K.cotensor _ B).obj ↦ Arrow.mk (ofHom k ◁ K.genericArrow B)) h).trans
      ((interval_cell K f (a ≫ r.left)).symm.trans
        (assoc_cell (ofHom a) (ofHom r.left) (rightRepresentationCell K f))))

/-- Base change of a specified identity section, with the original adjunction
as input. The conclusion includes the vertex and the restricted cell. -/
theorem restrict_identity (r : I ⟶ S) (b : ofHom (S).toIdentity ⊣ ofHom r)
    (v : r.left ≫ commaP0 K (𝟙 B) f = f)
    (e : Arrow.mk (ofHom r.left ◁ rightRepresentationCell K f) = Arrow.mk (𝟙 (ofHom f))) :
    Nonempty (ofHom q ⊣ ofHom (point K f a r)) ∧
    point K f a r ≫ commaP0 K (𝟙 B) (a ≫ f) = a ≫ f ∧
    Arrow.mk (ofHom (point K f a r) ◁ rightRepresentationCell K (a ≫ f)) =
      Arrow.mk (𝟙 (ofHom (a ≫ f))) := by
  refine ⟨adjunction K f a r b, (point_domain K f a r).trans (congrArg (a ≫ ·) v),
    (point_cell K f a r).trans ?_⟩
  have h := congrArg (Bicategory.precomp (of B) (ofHom a)).mapArrow.obj e
  exact h.trans (congrArg Arrow.mk (whiskerLeft_id (ofHom a) (ofHom f)))

/-- Example 3.6.12. The pulled-back identity section is a terminal point
in the actual fiber, represented by the identity of the composite. -/
theorem terminal_point (hT : IsTerminal T) :
    ∃ r : I ⟶ S, Nonempty (ofHom (S).toIdentity ⊣ ofHom r) ∧
      r.left ≫ commaP0 K (𝟙 B) f = f ∧
      Arrow.mk (ofHom r.left ◁ rightRepresentationCell K f) = Arrow.mk (𝟙 (ofHom f)) ∧
      point K f a r ≫ comparison K f a = a ≫ r.left ∧
      point K f a r ≫ commaP0 K (𝟙 B) (a ≫ f) = a ≫ f ∧
      Arrow.mk (ofHom (point K f a r) ◁ rightRepresentationCell K (a ≫ f)) =
        Arrow.mk (𝟙 (ofHom (a ≫ f))) ∧
      IsTerminalElement hT (ofHom (point K f a r)) := by
  obtain ⟨s, b, _, v, e, _⟩ := exists_rightRepresentationFiberedAdjunction K f
  let r := (S).ofSection s
  obtain ⟨h, w, t⟩ := restrict_identity K f a r b v e
  refine ⟨r, ⟨b⟩, v, e, point_comparison K f a r, w, t, ?_⟩
  unfold IsTerminalElement
  rw [hT.hom_ext (hT.from Q) q]
  exact h

end

end LeanFormalizations.InfinityCosmos.RightRepresentationFiber
