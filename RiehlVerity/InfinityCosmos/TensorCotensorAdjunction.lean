module

public import RiehlVerity.InfinityCosmos.GeneralizedAdjunction
public import RiehlVerity.InfinityCosmos.ExternalFullyFaithfulReflection
public import RiehlVerity.InfinityCosmos.LeftLiftingCommaCriterion
public import RiehlVerity.InfinityCosmos.CosmologicalComma
import all RiehlVerity.InfinityCosmos.GeneralizedAdjunction

/-!
# Tensors and cotensors of elements

[Elements, Definition 4.3.6](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=124), printed pp. 110–111.
Apply 3.5.3 to the colimit and limit of the same family of constant diagrams.
For endofunctors the two comparisons land in the same slice object, so their
composite (inverting the second) exhibits the tensor as left adjoint.
Individually, pull the comparisons back as in 4.1.3. At elements, the middle
comma object is isomorphic to the power of the original mapping space:
the power functor preserves comma objects and the diagonal on the terminal
object is an isomorphism.

Mathlib [pullback of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L141)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison)
and [bicategorical equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory Limits Bicategory SimplicialCategory Enriched

universe v u

namespace LeanFormalizations.InfinityCosmos.TensorCotensorAdjunction

open HomotopyTwoCategory DiagramLimits

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    (J : SSet.{v}) {A B T X Y : C}

local notation "δ" => SimplicialCotensor.diagonal (K.cotensor J A)

section Pair

variable (l r : A ⟶ A)

/-- The actual comparisons and their composite in the enriched slice over A × A. -/
theorem comparisons
    (η : ofHom δ ⟶ ofHom l ≫ ofHom δ) (ρ : ofHom r ≫ ofHom δ ⟶ ofHom δ)
    (hl : DiagramLimits.IsColimit K J A (ofHom δ) (ofHom l) η)
    (hr : DiagramLimits.IsLimit K J A (ofHom δ) (ofHom r) ρ) :
    ∃ (p : Bicategory.Equivalence (of (leftRepresentation K l)) (of (commaSlice K δ δ)))
      (q : Bicategory.Equivalence (of (rightRepresentation K r)) (of (commaSlice K δ δ)))
      (e : Bicategory.Equivalence (of (leftRepresentation K l)) (of (rightRepresentation K r))),
      p.hom = ofHom (leftLiftingCommaSliceHom K δ δ l η) ∧
      q.hom = ofHom (rightLiftingCommaSliceHom K δ δ r ρ) ∧ e.hom = p.hom ≫ q.inv := by
  obtain ⟨p, hp⟩ := (leftLifting_isAbsKan_iff_commaSliceEquivalence K δ δ l η).mp hl
  obtain ⟨q, hq⟩ := (rightLifting_isAbsKan_iff_commaSliceEquivalence K δ δ r ρ).mp hr
  exact ⟨p, q, GeneralizedAdjunction.comp p
    (Bicategory.Equivalence.mkOfAdjointifyCounit q.counit.symm q.unit.symm), hp, hq, rfl⟩

/-- Tensor by J is left adjoint to cotensor by J whenever both functors exist. -/
theorem adjunction
    (η : ofHom δ ⟶ ofHom l ≫ ofHom δ) (ρ : ofHom r ≫ ofHom δ ⟶ ofHom δ)
    (hl : DiagramLimits.IsColimit K J A (ofHom δ) (ofHom l) η)
    (hr : DiagramLimits.IsLimit K J A (ofHom δ) (ofHom r) ρ) :
    Nonempty (Bicategory.Adjunction (ofHom l) (ofHom r)) := by
  obtain ⟨_, _, e, _⟩ := comparisons K J l r η ρ hl hr
  exact (adjunction_iff_commaEquivalence K l r).mpr ⟨e⟩

end Pair
section Power

local notation "F" => underlyingFunctor (CosmologicalFunctor.enriched (cotensorCosmological K J))
local notation "ι" => SimplicialCotensor.diagonal (K.cotensor J T)

/-- The diagonal on elements intertwines constant elements and powered maps. -/
theorem leg (x : T ⟶ A) :
    (x ≫ δ) ≫ 𝟙 _ = ι ≫ (F).map x := by
  rw [Category.comp_id]
  change _ = ι ≫ (underlyingFunctor (SimplicialCotensor.enriched (K.cotensor J))).map x
  rw [SimplicialCotensor.enriched_map]
  exact (SimplicialCotensor.diagonal_naturality _ _ x).symm

/-- The diagonal change of base followed by the inverse cosmological comparison.
In particular this is a strict isomorphism for the original choice of terminal. -/
theorem power (hT : IsTerminal T) (x y : T ⟶ A) :
    ∃ i : mappingSpace K hT (x ≫ δ) (y ≫ δ) ≅ (K.cotensor J (mappingSpace K hT x y)).obj,
      i.hom ≫ ((cotensorCosmological K J).commaIso x y).hom =
        commaMap K (x ≫ δ) (y ≫ δ) ((F).map x) ((F).map y)
          ι (𝟙 _) ι (leg K J y) (leg K J x) := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  let := (cotensorCosmological K J).preservesTerminal
  let t : IsTerminal (K.cotensor J T).obj := IsTerminal.isTerminalObj F _ hT
  have hi : ι = (hT.uniqueUpToIso t).hom := t.hom_ext _ _
  have hp : IsIso (prod.map ι ι) := by
    rw [hi]
    exact (inferInstance : IsIso (prod.mapIso (hT.uniqueUpToIso t) (hT.uniqueUpToIso t)).hom)
  let s := GeneralizedAdjunction.square K (x ≫ δ) (y ≫ δ) ((F).map x) ((F).map y)
    ι ι (leg K J y) (leg K J x)
  let m := commaMap K (x ≫ δ) (y ≫ δ) ((F).map x) ((F).map y)
    ι (𝟙 _) ι (leg K J y) (leg K J x)
  have : IsIso m := s.isIso_fst_of_isIso hp
  let c := (cotensorCosmological K J).commaIso x y
  refine ⟨asIso m ≪≫ c.symm, ?_⟩
  change (m ≫ c.inv) ≫ c.hom = m
  rw [Category.assoc, c.inv_hom_id, Category.comp_id]

end Power
section Families

variable (a : Y ⟶ A) (x : X ⟶ A)

/-- Pull back just the tensor comparison along the test object x. -/
theorem tensor (l : Y ⟶ A) (η : ofHom (a ≫ δ) ⟶ ofHom l ≫ ofHom δ)
    (hl : DiagramLimits.IsColimit K J A (ofHom (a ≫ δ)) (ofHom l) η) :
    ∃ e : Bicategory.Equivalence (of (commaSlice K l x))
        (of (commaSlice K (a ≫ δ) (x ≫ δ))),
      (show commaSlice K l x ⟶ commaSlice K (a ≫ δ) (x ≫ δ) from e.hom).left ≫
        commaMap K (a ≫ δ) (x ≫ δ) (a ≫ δ) δ x (𝟙 _) (𝟙 Y) (Category.comp_id _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) =
      commaMap K l x l (𝟙 A) x (𝟙 A) (𝟙 Y) rfl
        ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        (leftLiftingCommaSliceHom K δ (a ≫ δ) l η).left := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  obtain ⟨p, hp⟩ := (leftLifting_isAbsKan_iff_commaSliceEquivalence K δ (a ≫ δ) l η).mp hl
  obtain ⟨e, he⟩ := GeneralizedAdjunction.pull K
    (p := leftRepresentation K l) (q := commaSlice K (a ≫ δ) δ)
    (s := commaSlice K l x) (t := commaSlice K (a ≫ δ) (x ≫ δ))
    (prod.map x (𝟙 Y)) _ _
    (GeneralizedAdjunction.square K l x l (𝟙 A) x (𝟙 Y) rfl
      ((Category.comp_id _).trans (Category.id_comp _).symm))
    (GeneralizedAdjunction.square K (a ≫ δ) (x ≫ δ) (a ≫ δ) δ x (𝟙 Y) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)) p
  rw [hp] at he
  exact ⟨e, he⟩

/-- Pull back just the cotensor comparison, with the reversed order of probes. -/
theorem cotensor (r : Y ⟶ A) (ρ : ofHom r ≫ ofHom δ ⟶ ofHom (a ≫ δ))
    (hr : DiagramLimits.IsLimit K J A (ofHom (a ≫ δ)) (ofHom r) ρ) :
    ∃ e : Bicategory.Equivalence (of (commaSlice K x r))
        (of (commaSlice K (x ≫ δ) (a ≫ δ))),
      (show commaSlice K x r ⟶ commaSlice K (x ≫ δ) (a ≫ δ) from e.hom).left ≫
        commaMap K (x ≫ δ) (a ≫ δ) δ (a ≫ δ) (𝟙 Y) (𝟙 _) x
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) =
      commaMap K x r (𝟙 A) r (𝟙 Y) (𝟙 A) x
        ((Category.comp_id _).trans (Category.id_comp _).symm) rfl ≫
        (rightLiftingCommaSliceHom K δ (a ≫ δ) r ρ).left := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  obtain ⟨q, hq⟩ := (rightLifting_isAbsKan_iff_commaSliceEquivalence K δ (a ≫ δ) r ρ).mp hr
  obtain ⟨e, he⟩ := GeneralizedAdjunction.pull K
    (p := rightRepresentation K r) (q := commaSlice K δ (a ≫ δ))
    (s := commaSlice K x r) (t := commaSlice K (x ≫ δ) (a ≫ δ))
    (prod.map (𝟙 Y) x) _ _
    (GeneralizedAdjunction.square K x r (𝟙 A) r (𝟙 Y) x
      ((Category.comp_id _).trans (Category.id_comp _).symm) rfl)
    (GeneralizedAdjunction.square K (x ≫ δ) (a ≫ δ) δ (a ≫ δ) (𝟙 Y) x
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)) q
  rw [hq] at he
  exact ⟨e, he⟩

end Families
section Elements

variable (hT : IsTerminal T) (a x : T ⟶ A)

/-- The pointwise tensor formula uses no cotensor of an element. -/
theorem tensorMapping (l : T ⟶ A) (η : ofHom (a ≫ δ) ⟶ ofHom l ≫ ofHom δ)
    (hl : DiagramLimits.IsColimit K J A (ofHom (a ≫ δ)) (ofHom l) η) :
    ∃ (e : Bicategory.Equivalence (of (mappingSpace K hT l x))
        (of (mappingSpace K hT (a ≫ δ) (x ≫ δ))))
      (i : mappingSpace K hT (a ≫ δ) (x ≫ δ) ≅ (K.cotensor J (mappingSpace K hT a x)).obj)
      (d : Bicategory.Equivalence (of (mappingSpace K hT l x))
        (of (K.cotensor J (mappingSpace K hT a x)).obj)),
      d.hom = e.hom ≫ ofHom i.hom := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  obtain ⟨s, _⟩ := tensor K J a x l η hl
  obtain ⟨i, _⟩ := power K J hT a x
  let e := mapEquivalence (mapEnriched (Slice.forget K (T ⨯ T))) s
  exact ⟨e, i, GeneralizedAdjunction.comp e (GeneralizedAdjunction.equiv (C := C) i), rfl⟩

/-- Dually, for just one cotensor of one element. -/
theorem cotensorMapping (r : T ⟶ A) (ρ : ofHom r ≫ ofHom δ ⟶ ofHom (a ≫ δ))
    (hr : DiagramLimits.IsLimit K J A (ofHom (a ≫ δ)) (ofHom r) ρ) :
    ∃ (e : Bicategory.Equivalence (of (mappingSpace K hT x r))
        (of (mappingSpace K hT (x ≫ δ) (a ≫ δ))))
      (i : mappingSpace K hT (x ≫ δ) (a ≫ δ) ≅ (K.cotensor J (mappingSpace K hT x a)).obj)
      (d : Bicategory.Equivalence (of (mappingSpace K hT x r))
        (of (K.cotensor J (mappingSpace K hT x a)).obj)),
      d.hom = e.hom ≫ ofHom i.hom := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  obtain ⟨s, _⟩ := cotensor K J a x r ρ hr
  obtain ⟨i, _⟩ := power K J hT x a
  let e := mapEquivalence (mapEnriched (Slice.forget K (T ⨯ T))) s
  exact ⟨e, i, GeneralizedAdjunction.comp e (GeneralizedAdjunction.equiv (C := C) i), rfl⟩

end Elements

end

end LeanFormalizations.InfinityCosmos.TensorCotensorAdjunction
