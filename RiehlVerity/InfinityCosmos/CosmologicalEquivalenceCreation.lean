module

public import RiehlVerity.InfinityCosmos.CosmologicalRightInverseAdjunctions
public import RiehlVerity.InfinityCosmos.RepresentableEquivalenceOfInverse

/-!
# Creating equivalences with both adjunction cells

[Riehl–Verity, Elements, Lemma 1.3.12, pp. 30–31](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=44)
and [Exercise 1.4.vi, p. 38](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=52).

Restrict the fixed-pair adjunction bijection using both invertibility
criteria. Lift the two arrows by local essential surjectivity, transport
the target adjunction along the two comparisons, and recover it as a whole.
The representable criteria use these data in the homotopy 2-category.
The comparisons do not assert equality of the lifted arrows with their
targets or identify spaces of coherent choices.

Mathlib (Apache-2.0, see LICENSES/Mathlib-Apache-2.0.txt):
[restriction of an equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Basic.lean#L263-L267)
by Leonardo de Moura and Mario Carneiro (copyright 2015 Microsoft Corporation),
[essential preimages](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EssentialImage.lean#L125-L132)
by Bhavik Mehta (copyright 2020), and
[adjoint equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L242-L290)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno).
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.CosmologicalFunctor.IsBiequivalence

open InfinityCosmos HomotopyTwoCategory

noncomputable section

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [SimplicialCategory C] [SimplicialCategory D]
  {K : InfinityCosmos C} {L : InfinityCosmos D} {F : CosmologicalFunctor K L}
  (hF : F.IsBiequivalence)

local notation "H" => F.homotopyTwoFunctor
local notation "G" => underlyingFunctor F.enriched

section

variable {X Y : HomotopyTwoCategory C}

/-- The bijection on adjunctions restricts to one on adjoint equivalences
with both 1-cells fixed. -/
def adjointEquivalenceEquiv (f : X ⟶ Y) (g : Y ⟶ X) :
    {a : Bicategory.Adjunction f g // IsIso a.unit ∧ IsIso a.counit} ≃
    {b : Bicategory.Adjunction ((H).map f) ((H).map g) // IsIso b.unit ∧ IsIso b.counit} :=
  (hF.adjunctionEquiv f g).subtypeEquiv fun a ↦
    and_congr (hF.isIso_mapAdjunction_unit_iff a).symm
      (hF.isIso_mapAdjunction_counit_iff a).symm

include hF in
/-- Lift both members of a specified adjoint equivalence. The comparison
recovers the whole transported adjunction, hence both specified cells. -/
theorem exists_adjointEquivalence_lift
    {p : (H).obj X ⟶ (H).obj Y} {q : (H).obj Y ⟶ (H).obj X}
    (b : Bicategory.Adjunction p q) (hb₁ : IsIso b.unit) (hb₂ : IsIso b.counit) :
    ∃ (f : X ⟶ Y) (g : Y ⟶ X) (a : Bicategory.Adjunction f g)
      (i : (H).map f ≅ p) (j : (H).map g ≅ q),
      IsIso a.unit ∧ IsIso a.counit ∧
      (H).mapAdjunction a = transportRightAdjoint (transportLeftAdjoint b i) j := by
  let P := (H).mapFunctor X Y
  let Q := (H).mapFunctor Y X
  let : P.IsEquivalence := hF.toHomotopyTwoCategory.localEquivalence X Y
  let : Q.IsEquivalence := hF.toHomotopyTwoCategory.localEquivalence Y X
  let f := P.objPreimage p
  let g := Q.objPreimage q
  let i : (H).map f ≅ p := P.objObjPreimageIso p
  let j : (H).map g ≅ q := Q.objObjPreimageIso q
  let t := transportRightAdjoint (transportLeftAdjoint b i) j
  have hu : IsIso t.unit := by
    change IsIso ((b.unit ≫ i.inv ▷ q) ≫ (H).map f ◁ j.inv)
    infer_instance
  have hc : IsIso t.counit := by
    change IsIso (j.hom ▷ (H).map f ≫ q ◁ i.hom ≫ b.counit)
    infer_instance
  obtain ⟨a, ha⟩ := (hF.adjointEquivalenceEquiv f g).surjective ⟨t, hu, hc⟩
  exact ⟨f, g, a.val, i, j, a.property.1, a.property.2, congrArg Subtype.val ha⟩

end

variable {A B : C}

include hF in
/-- Lemma 1.3.12(i), for the original 1-cell and its literal image. -/
theorem representableEquivalence_iff (f : A ⟶ B) :
    IsRepresentableEquivalence f ↔ IsRepresentableEquivalence ((G).map f) := by
  refine ⟨fun hf ↦ ?_, IsRepresentableEquivalence.of_map F.enriched hF.localEquivalence f⟩
  let e := equivalenceOfRepresentableEquivalence K hf
  let b := hF.adjointEquivalenceEquiv (ofHom f) e.inv
    ⟨e.adj, (inferInstance : IsIso e.unit.hom), (inferInstance : IsIso e.counit.hom)⟩
  have hu : IsIso b.val.unit := b.property.1
  have hc : IsIso b.val.counit := b.property.2
  let u := asIso b.val.unit
  let c := asIso b.val.counit
  exact isRepresentableEquivalence_of_inverse L (g := (H).map e.inv) u c

include hF in
/-- Create an equivalence with prescribed target arrow up to an invertible
2-cell. Both source arrows are obtained from the same adjoint equivalence. -/
theorem createRepresentableEquivalence (p : (G).obj A ⟶ (G).obj B)
    (hp : IsRepresentableEquivalence p) :
    ∃ f : A ⟶ B, IsRepresentableEquivalence f ∧ Nonempty (ofHom ((G).map f) ≅ ofHom p) := by
  let e := equivalenceOfRepresentableEquivalence L hp
  have hue : IsIso e.adj.unit := (inferInstance : IsIso e.unit.hom)
  have hce : IsIso e.adj.counit := (inferInstance : IsIso e.counit.hom)
  obtain ⟨f, g, a, i, _, hu, hc, _⟩ := hF.exists_adjointEquivalence_lift
    (X := of A) (Y := of B) e.adj hue hce
  let u := asIso a.unit
  let c := asIso a.counit
  exact ⟨f, isRepresentableEquivalence_of_inverse K (g := g) u c, ⟨i⟩⟩

include hF in
/-- Lemma 1.3.12(ii). The reverse implication is Exercise 1.4.vi. -/
theorem equivalentObjects_iff (A B : C) :
    (∃ f : A ⟶ B, IsRepresentableEquivalence f) ↔
      ∃ p : (G).obj A ⟶ (G).obj B, IsRepresentableEquivalence p := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, (hF.representableEquivalence_iff f).mp hf⟩
  · rintro ⟨p, hp⟩
    obtain ⟨f, hf, _⟩ := hF.createRepresentableEquivalence p hp
    exact ⟨f, hf⟩

end

end LeanFormalizations.CosmologicalFunctor.IsBiequivalence
