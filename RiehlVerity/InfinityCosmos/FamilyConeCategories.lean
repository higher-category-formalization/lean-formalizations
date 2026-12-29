/-
Copyright (c) 2026 The lean-formalizations contributors.
The second-projection square adapts the first-projection proof from Mathlib.
Copyright (c) 2022 Kim Morrison. All rights reserved.
Authors of the cited file: Kim Morrison, Joël Riou, Calle Sönne
SPDX-License-Identifier: Apache-2.0
-/
module

public import RiehlVerity.InfinityCosmos.CommaFibration
public import RiehlVerity.InfinityCosmos.CommaClassification
public import RiehlVerity.InfinityCosmos.DiagramLimits
public import RiehlVerity.InfinityCosmos.InternalDiagramRestriction
import all RiehlVerity.InfinityCosmos.CommaFibration
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Cones and cocones over families of diagrams

[Riehl–Verity, Elements, Definition 4.2.1, p. 105](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=119).

Use the two comma objects of the constant diagram map and the family.
The parameter is the codomain projection for cones and the domain projection
for cocones. The two constructions commute with change of parameter by
strict pullbacks. The fixed-leg classification is separately taken modulo
isomorphism over the two legs, as in Proposition 3.4.7.

Mathlib, Apache-2.0 (see LICENSES/Mathlib-Apache-2.0.txt), Kim Morrison,
Joël Riou and Calle Sönne:
[pasting pullbacks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L189)
and [product pullback](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L338-L351).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable (K : InfinityCosmos C) {A H D E F X : C}

namespace FamilyCones

variable (δ : A ⟶ H) (d : D ⟶ H)

/-- Cones over the family, with summit at the source of the comma cell. -/
abbrev cones := comma K δ d

/-- Cocones under the family, with summit at the target of the comma cell. -/
abbrev cocones := comma K d δ

omit [SimplicialCategory C] in
private theorem snd_square [HasBinaryProducts C] (u : D ⟶ E) (B : C) :
    IsPullback prod.snd (prod.map (𝟙 B) u) u prod.snd where
  isLimit' := ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ prod.lift (s.snd ≫ prod.fst) s.fst)
    (by intro s; simp)
    (by intro s; apply prod.hom_ext <;> simp [PullbackCone.condition])
    (by
      intro s m h₀ h₁
      apply prod.hom_ext
      · rw [prod.lift_fst, ← h₁, Category.assoc, prod.map_fst, Category.comp_id]
      · rw [prod.lift_snd, h₀])⟩

variable (d' : E ⟶ H) (u : D ⟶ E) (h : d = u ≫ d')

/-- The comparison induced by a map of families over the same diagram object. -/
def mapCones : cones K δ d ⟶ cones K δ d' :=
  commaMap K δ d δ d' u (𝟙 H) (𝟙 A) ((Category.comp_id d).trans h) (by simp)

/-- The corresponding comparison for cocones. -/
def mapCocones : cocones K δ d ⟶ cocones K δ d' :=
  commaMap K d δ d' δ (𝟙 A) (𝟙 H) u (by simp) ((Category.comp_id d).trans h)

-- Keep the original cospan in the type of the comparison. In the
-- two-factor comparison of 3.4.i it is first postcomposed by an identity.
private theorem reindex_square {A' D' : C} (a : A' ⟶ H) (b : D' ⟶ H)
    (r : D ⟶ D') (q : A ⟶ A') (hb : d ≫ 𝟙 H = r ≫ b) (ha : δ ≫ 𝟙 H = q ≫ a) :
    let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
    IsPullback (commaProjection K δ d) (commaMap K δ d a b r (𝟙 H) q hb ha)
      (prod.map r q) (commaProjection K a b) := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  let square (f : A ⟶ H) (g : D ⟶ H) (hg : g = r ≫ b) (hf : f = q ≫ a) :=
    IsPullback (commaProjection K f g)
      (commaMap K f g a b r (𝟙 H) q ((Category.comp_id g).trans hg)
        ((Category.comp_id f).trans hf)) (prod.map r q) (commaProjection K a b)
  have hs : square (δ ≫ 𝟙 H) (d ≫ 𝟙 H) hb ha :=
    commaMapBaseChange_isPullback K δ d a b r (𝟙 H) q hb ha
  simp only [Category.comp_id] at hs
  exact hs

/-- Reindexing cones is a strict pullback over the family parameter. -/
theorem cones_isPullback :
    IsPullback (commaP1 K δ d) (mapCones K δ d d' u h) u (commaP1 K δ d') := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  have a := reindex_square K δ d δ d' u (𝟙 A) ((Category.comp_id d).trans h) (by simp)
  simpa only [commaProjection_eq_prod_lift, prod.lift_fst, mapCones] using
    a.paste_horiz (IsPullback.of_prod_fst_with_id u A)

/-- Reindexing cocones is a strict pullback over the family parameter. -/
theorem cocones_isPullback :
    IsPullback (commaP0 K d δ) (mapCocones K δ d d' u h) u (commaP0 K d' δ) := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  have a := reindex_square K d δ d' δ (𝟙 A) u (by simp) ((Category.comp_id d).trans h)
  simpa only [commaProjection_eq_prod_lift, prod.lift_snd, mapCocones] using
    a.paste_horiz (snd_square u A)

/-- Both the summit and the entire representing arrow are retained. -/
theorem mapCones_data :
    mapCones K δ d d' u h ≫ commaP0 K δ d' = commaP0 K δ d ∧
    mapCones K δ d d' u h ≫ commaToInterval K δ d' = commaToInterval K δ d := by
  simp only [mapCones, commaMap_p0, commaMap_toInterval, SimplicialCotensor.postcompose_id,
    Category.comp_id, and_self]

/-- Both the summit and the entire representing arrow are retained. -/
theorem mapCocones_data :
    mapCocones K δ d d' u h ≫ commaP1 K d' δ = commaP1 K d δ ∧
    mapCocones K δ d d' u h ≫ commaToInterval K d' δ = commaToInterval K d δ := by
  simp only [mapCocones, commaMap_p1, commaMap_toInterval, SimplicialCotensor.postcompose_id,
    Category.comp_id, and_self]

/-- The two categories for any family are obtained by pulling back from
the universal diagram. A single diagram has terminal parameter object. -/
theorem from_universal :
    IsPullback (commaP1 K δ d) (mapCones K δ d (𝟙 H) d (Category.comp_id d).symm)
      d (commaP1 K δ (𝟙 H)) ∧
    IsPullback (commaP0 K d δ) (mapCocones K δ d (𝟙 H) d (Category.comp_id d).symm)
      d (commaP0 K (𝟙 H) δ) :=
  ⟨cones_isPullback .., cocones_isPullback ..⟩

/-- Reindexing along a composite uses the actual comparisons in order. -/
theorem map_comp (d'' : F ⟶ H) (v : E ⟶ F) (k : d' = v ≫ d'') :
    let w : d = (u ≫ v) ≫ d'' := by rw [h, k, Category.assoc]
    mapCones K δ d d'' (u ≫ v) w = mapCones K δ d d' u h ≫ mapCones K δ d' d'' v k ∧
    mapCocones K δ d d'' (u ≫ v) w = mapCocones K δ d d' u h ≫ mapCocones K δ d' d'' v k := by
  dsimp only [mapCones, mapCocones]
  constructor <;> rw [← commaMap_comp] <;> simp only [Category.id_comp]

/-- Reindexing by the identity fixes both categories strictly. -/
theorem map_id :
    mapCones K δ d d (𝟙 D) (Category.id_comp d).symm = 𝟙 _ ∧
    mapCocones K δ d d (𝟙 D) (Category.id_comp d).symm = 𝟙 _ :=
  ⟨commaMap_id .., commaMap_id ..⟩

/-- For a fixed summit and parameter, maps from an arbitrary probe
classify cone cells up to isomorphism over both projections. -/
def coneCells (s : of X ⟶ of A) (t : of X ⟶ of D) :
    Quotient (commaFiberedIsoSetoid K δ d s t) ≃ (s ≫ ofHom δ ⟶ t ≫ ofHom d) :=
  commaClassification K δ d s t

/-- The corresponding cocone cell has the opposite direction. -/
def coconeCells (s : of X ⟶ of A) (t : of X ⟶ of D) :
    Quotient (commaFiberedIsoSetoid K d δ t s) ≃ (t ≫ ofHom d ⟶ s ≫ ofHom δ) :=
  commaClassification K d δ t s

/-- On a representative, paste the cone comma cell. -/
@[simp] theorem coneCells_mk (s : of X ⟶ of A) (t : of X ⟶ of D)
    (a : CommaMap K δ d s t) :
    coneCells K δ d s t ⟦a⟧ = commaPastedCell K δ d s t a :=
  commaClassification_mk ..

/-- On a representative, paste the cocone comma cell. -/
@[simp] theorem coconeCells_mk (s : of X ⟶ of A) (t : of X ⟶ of D)
    (a : CommaMap K d δ t s) :
    coconeCells K δ d s t ⟦a⟧ = commaPastedCell K d δ t s a :=
  commaClassification_mk ..

open scoped Bicategory in
/-- In particular, classify ordinary cone cells on the given family
itself, with its parameter projection fixed to the identity. -/
def familyConeCells (s : of D ⟶ of A) :
    Quotient (commaFiberedIsoSetoid K δ d s (𝟙 _)) ≃ (s ≫ ofHom δ ⟶ ofHom d) :=
  (coneCells K δ d s (𝟙 _)).trans ((Iso.refl _).homCongr (λ_ (ofHom d)))

open scoped Bicategory in
/-- The same classification for cocone cells on the given family. -/
def familyCoconeCells (s : of D ⟶ of A) :
    Quotient (commaFiberedIsoSetoid K d δ (𝟙 _) s) ≃ (ofHom d ⟶ s ≫ ofHom δ) :=
  (coconeCells K δ d s (𝟙 _)).trans ((λ_ (ofHom d)).homCongr (Iso.refl _))

end FamilyCones

namespace DiagramLimits

variable (J : SSet.{v}) (A : C) (d : D ⟶ (K.cotensor J A).obj)

/-- Elements 4.2.1, cones over a family of simplicial diagrams. -/
abbrev cones := FamilyCones.cones K (K.cotensor J A).diagonal d

/-- Elements 4.2.1, cocones under a family of simplicial diagrams. -/
abbrev cocones := FamilyCones.cocones K (K.cotensor J A).diagonal d

end DiagramLimits

namespace InternalDiagramRestriction

variable [HasBinaryProducts C] {K : InfinityCosmos C} (S : CartesianClosed K)
    {T : C} (hT : IsTerminal T) (J A : C) (d : D ⟶ diagrams S J A)

/-- Elements 4.2.1, cones over a family of internally indexed diagrams. -/
abbrev cones := FamilyCones.cones K (constant S hT J A) d

/-- Elements 4.2.1, cocones under a family of internally indexed diagrams. -/
abbrev cocones := FamilyCones.cocones K (constant S hT J A) d

end InternalDiagramRestriction

end

end LeanFormalizations.InfinityCosmos
