module

public import RiehlVerity.InfinityCosmos.RightCommaClassification
public import RiehlVerity.InfinityCosmos.CommaFibration
public import RiehlVerity.InfinityCosmos.FiberedBaseChange
public import RiehlVerity.InfinityCosmos.SmotheringEquivalences
public import RiehlVerity.InfinityCosmos.MappingSpace
import all RiehlVerity.InfinityCosmos.CommaFibration

/-!
# Adjunctions at generalized elements

[Elements, Corollary 4.1.3 and Remark 4.1.4](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=117),
printed p. 103. Pull the representing equivalence back along the ordered
product of the two probes. Identify the chosen pullbacks with the two
comma objects in the enriched slice. The actual transposing comparison
commutes with the two maps of comma objects. At terminal probes this
gives the mapping space equivalence. Pointwise detection (12.2.15)
requires additional hypotheses and is separate.

Mathlib [pullback uniqueness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L165-L184)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison),
[slice isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Comma.lean#L654-L662)
by Christian Merten (copyright 2024 Christian Merten), and
[bicategorical equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory Limits Bicategory SimplicialCategory Enriched
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos.GeneralizedAdjunction

open HomotopyTwoCategory Slice

noncomputable section

-- Compose with the actual slice isomorphisms, as in FullyFaithfulComma.
private def comp {L : Type*} [Bicategory L] {a b c : L}
    (e : Bicategory.Equivalence a b) (d : Bicategory.Equivalence b c) :
    Bicategory.Equivalence a c :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (e.unit ≪⊗≫ (e.hom ◁ᵢ d.unit) ▷ᵢ e.inv ≪⊗≫
      Iso.refl ((e.hom ≫ d.hom) ≫ d.inv ≫ e.inv))
    (Iso.refl ((d.inv ≫ e.inv) ≫ e.hom ≫ d.hom) ≪⊗≫
      (d.inv ◁ᵢ e.counit) ▷ᵢ d.hom ≪⊗≫ d.counit)

private def equiv {C : Type*} [Category C] [SimplicialCategory C] {a b : C}
    (e : a ≅ b) : Bicategory.Equivalence (of a) (of b) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso (show 𝟙 (of a) = ofHom e.hom ≫ ofHom e.inv from e.hom_inv_id.symm))
    (eqToIso (show ofHom e.inv ≫ ofHom e.hom = 𝟙 (of b) from e.inv_hom_id))

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] (K : InfinityCosmos D)
    {A B X Y T : D}

private theorem pull {p q : K.Slice B} {s t : K.Slice X}
    (k : X ⟶ B) (h : s.left ⟶ p.left) (j : t.left ⟶ q.left)
    (hs : IsPullback h s.projection p.projection k)
    (ht : IsPullback j t.projection q.projection k)
    (e : Bicategory.Equivalence (of p) (of q)) :
    ∃ d : Bicategory.Equivalence (of s) (of t),
      (show s ⟶ t from d.hom).left ≫ j = h ≫ (show p ⟶ q from e.hom).left := by
  let i : s ≅ reindexObj K k p :=
    MorphismProperty.Over.isoMk (hs.isoIsPullback _ _ (reindex_isPullback K k p))
      (hs.isoIsPullback_hom_snd _ _ (reindex_isPullback K k p))
  let l : t ≅ reindexObj K k q :=
    MorphismProperty.Over.isoMk (ht.isoIsPullback _ _ (reindex_isPullback K k q))
      (ht.isoIsPullback_hom_snd _ _ (reindex_isPullback K k q))
  have hi : i.hom.left ≫ reindexFst K k p = h :=
    hs.isoIsPullback_hom_fst _ _ (reindex_isPullback K k p)
  have hl : l.inv.left ≫ j = reindexFst K k q :=
    ht.isoIsPullback_inv_fst _ _ (reindex_isPullback K k q)
  let g : p ⟶ q := e.hom
  let F := reindex K k
  let m : Bicategory.Equivalence (of (reindexObj K k p)) (of (reindexObj K k q)) :=
    mapEquivalence (mapEnriched F) e
  refine ⟨comp (equiv i) (comp m (equiv l.symm)), ?_⟩
  change (i.hom.left ≫ ((underlyingFunctor F).map g).left ≫ l.inv.left) ≫ j = h ≫ g.left
  erw [Category.assoc, Category.assoc, hl, reindex_left K k g, ← Category.assoc, hi]

-- Remove the identity postcomposition in commaMapBaseChange_isPullback,
-- following the reindexing square in FamilyConeCategories.
private theorem square {H : D} (f : Y ⟶ H) (g : X ⟶ H) (f' : B ⟶ H) (g' : A ⟶ H)
    (a : X ⟶ A) (b : Y ⟶ B) (hg : g ≫ 𝟙 H = a ≫ g') (hf : f ≫ 𝟙 H = b ≫ f') :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    IsPullback (commaMap K f g f' g' a (𝟙 H) b hg hf) (commaProjection K f g)
      (commaProjection K f' g') (prod.map a b) := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  let sq (i : Y ⟶ H) (j : X ⟶ H) (w : j = a ≫ g') (z : i = b ≫ f') :=
    IsPullback (commaProjection K i j)
      (commaMap K i j f' g' a (𝟙 H) b ((Category.comp_id j).trans w)
        ((Category.comp_id i).trans z)) (prod.map a b) (commaProjection K f' g')
  have hs : sq (f ≫ 𝟙 H) (g ≫ 𝟙 H) hg hf :=
    commaMapBaseChange_isPullback K f g f' g' a (𝟙 H) b hg hf
  simp only [Category.comp_id] at hs
  exact hs.flip

variable (f : B ⟶ A) (u : A ⟶ B) (a : X ⟶ A) (b : Y ⟶ B)

/-- The equivalence induced by the given counit over the ordered product
of the two parameters commutes with the maps to the original representations. -/
theorem transposing (d : Bicategory.Adjunction (ofHom f) (ofHom u)) :
    ∃ e : Bicategory.Equivalence (of (commaSlice K b (a ≫ u))) (of (commaSlice K (b ≫ f) a)),
      (show commaSlice K b (a ≫ u) ⟶ commaSlice K (b ≫ f) a from e.hom).left ≫
        commaMap K (b ≫ f) a f (𝟙 A) a (𝟙 A) b rfl (Category.comp_id _) =
      commaMap K b (a ≫ u) (𝟙 B) u a (𝟙 B) b (Category.comp_id _) rfl ≫
        (rightLiftingCommaSliceHom K f (𝟙 A) u d.counit).left := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  obtain ⟨e, he⟩ := exists_transposingEquivalence K f u d
  obtain ⟨m, w⟩ := pull K (p := rightRepresentation K u) (q := leftRepresentation K f)
    (s := commaSlice K b (a ≫ u)) (t := commaSlice K (b ≫ f) a) (prod.map a b) _ _
    (square K b (a ≫ u) (𝟙 B) u a b (Category.comp_id _) rfl)
    (square K (b ≫ f) a f (𝟙 A) a b rfl (Category.comp_id _)) e
  rw [he] at w
  exact ⟨m, w⟩

/-- Elements 4.1.3. Existence over every pair of generalized elements is
sufficient: the two identity elements recover Proposition 4.1.1. -/
theorem adjunction_iff :
    Nonempty (Bicategory.Adjunction (ofHom f) (ofHom u)) ↔
    ∀ (X Y : D) (a : X ⟶ A) (b : Y ⟶ B),
      Nonempty (Bicategory.Equivalence (of (commaSlice K (b ≫ f) a))
        (of (commaSlice K b (a ≫ u)))) := by
  constructor
  · rintro ⟨d⟩ X Y a b
    obtain ⟨e, _⟩ := transposing K f u a b d
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm⟩
  · intro h
    have e := h A B (𝟙 A) (𝟙 B)
    rw [Category.id_comp, Category.id_comp] at e
    exact (adjunction_iff_commaEquivalence K f u).mpr e

/-- Remark 4.1.4, the induced equivalence of internal mapping spaces
with the square specifying its forward map. -/
theorem mapping (hT : IsTerminal T) (x : T ⟶ A) (y : T ⟶ B)
    (d : Bicategory.Adjunction (ofHom f) (ofHom u)) :
    ∃ e : Bicategory.Equivalence (of (mappingSpace K hT y (x ≫ u)))
        (of (mappingSpace K hT (y ≫ f) x)),
      (show mappingSpace K hT y (x ≫ u) ⟶ mappingSpace K hT (y ≫ f) x from e.hom) ≫
        commaMap K (y ≫ f) x f (𝟙 A) x (𝟙 A) y rfl (Category.comp_id _) =
      commaMap K y (x ≫ u) (𝟙 B) u x (𝟙 B) y (Category.comp_id _) rfl ≫
        (rightLiftingCommaSliceHom K f (𝟙 A) u d.counit).left := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  obtain ⟨e, h⟩ := transposing K f u x y d
  let j : commaSlice K y (x ≫ u) ⟶ commaSlice K (y ≫ f) x := e.hom
  have w : (underlyingFunctor (Slice.forget K (T ⨯ T))).map j = j.left := by
    apply (eHomEquiv SSet).injective
    exact (Equiv.apply_symm_apply (eHomEquiv SSet) _).trans (point_forget j)
  refine ⟨mapEquivalence (mapEnriched (Slice.forget K (T ⨯ T))) e, ?_⟩
  exact (congrArg (· ≫ commaMap K (y ≫ f) x f (𝟙 A) x (𝟙 A) y rfl
    (Category.comp_id _)) w).trans h

end

end LeanFormalizations.InfinityCosmos.GeneralizedAdjunction
