module

public import RiehlVerity.InfinityCosmos.SimplicialBinaryProduct

/-!
# Transposition for an internal exponential

Riehl–Verity, *Elements of ∞-Category Theory*, Definition 1.2.23.
A single internal exponential is specified by its evaluation and the
invertibility of the induced simplicial comparison. Its transpositions
are enriched natural in the parameter object in both product orders.

The construction uses Mathlib's
[enriched functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Basic.lean#L289-L310)
by Kim Morrison (copyright (c) 2021 Kim Morrison),
[enriched whiskering and its exchange law](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L67-L164)
by Joël Riou (copyright (c) 2024 Joël Riou),
[swapping factors of binary products](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L272-L293)
by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison),
[cartesian lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L232-L265)
by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier
(copyright (c) 2019 Kim Morrison and Adam Topaz), and
[transport on homs](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/HomCongr.lean#L39-L51)
by Yury Kudryashov (copyright (c) 2019 Yury Kudryashov).
All rights reserved. Mathlib and adapted portions are licensed under
Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Enriched SimplicialCategory MonoidalCategory
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd lift_fst_assoc toUnit)

universe v u

namespace LeanFormalizations.InfinityCosmos

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasBinaryProducts C]

/-- The canonical comparison induced by evaluation, using the actual
simplicial action of multiplication on the right. -/
def exponentialComparison (K : InfinityCosmos C) {B D E : C} (ev : E ⨯ B ⟶ D) (X : C) :
    sHom X E ⟶ sHom (X ⨯ B) D :=
  (SimplicialBinaryProduct.fixedRight K B).map X E ≫ eHomWhiskerLeft SSet.{v} (X ⨯ B) ev

/-- An internal exponential with its actual evaluation and universal
property. The ordinary binary products can be supplied by `K`. -/
structure SimplicialExponential (K : InfinityCosmos C) (B D : C) where
  /-- The exponential object. -/
  obj : C
  /-- The evaluation map. -/
  eval : obj ⨯ B ⟶ D
  /-- For every parameter object, evaluation induces a simplicial isomorphism. -/
  isIso_comparison (X : C) : IsIso (exponentialComparison K eval X)

namespace SimplicialExponential

open SimplicialBinaryProduct

variable {K : InfinityCosmos C} {B D X Y : C} (T : SimplicialExponential K B D)

/-- The simplicial comparison and its inverse, transposition. -/
def homIso (X : C) : sHom X T.obj ≅ sHom (X ⨯ B) D :=
  letI := T.isIso_comparison X
  asIso (exponentialComparison K T.eval X)

omit [HasBinaryProducts C] in
private theorem comparison_naturality (F : EnrichedFunctor SSet.{v} C C)
    {E : C} (ev : F.obj E ⟶ D) :
    sHomComp Y X E ≫ (F.map Y E ≫ eHomWhiskerLeft SSet.{v} (F.obj Y) ev) =
      (F.map Y X ⊗ₘ (F.map X E ≫ eHomWhiskerLeft SSet.{v} (F.obj X) ev)) ≫
        sHomComp (F.obj Y) (F.obj X) D := by
  rw [← Category.assoc, F.map_comp, Category.assoc, eComp_eHomWhiskerLeft, ← Category.assoc,
    tensorHom_comp_whiskerLeft]

/-- Evaluation commutes with precomposition by arbitrary simplices of the
parameter hom, using multiplication on the right. -/
theorem homIso_naturality :
    sHomComp Y X T.obj ≫ (T.homIso Y).hom =
      ((fixedRight K B).map Y X ⊗ₘ (T.homIso X).hom) ≫ sHomComp (Y ⨯ B) (X ⨯ B) D :=
  comparison_naturality (fixedRight K B) T.eval

private theorem inverse_naturality {P Q R S U V : SSet.{v}}
    (g : P ⟶ Q) (i : R ≅ S) (j : U ≅ V) (c : P ⊗ R ⟶ U) (d : Q ⊗ S ⟶ V)
    (h : c ≫ j.hom = (g ⊗ₘ i.hom) ≫ d) :
    (g ⊗ₘ 𝟙 S) ≫ d ≫ j.inv = (𝟙 P ⊗ₘ i.inv) ≫ c := by
  apply (cancel_mono j.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h]
  rw [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Iso.inv_hom_id]

/-- Transposition commutes with precomposition by arbitrary simplices of
the parameter hom, using multiplication on the right. -/
theorem homIso_inv_naturality :
    ((fixedRight K B).map Y X ⊗ₘ 𝟙 _) ≫ sHomComp (Y ⨯ B) (X ⨯ B) D ≫ (T.homIso Y).inv =
      (𝟙 _ ⊗ₘ (T.homIso X).inv) ≫ sHomComp Y X T.obj :=
  inverse_naturality _ _ _ _ _ T.homIso_naturality

/-- Swapping factors commutes with the simplicial action of binary products. -/
theorem mapHom_braiding (K : InfinityCosmos C) (A B A' B' : C) :
    mapHom K A B A' B' ≫ eHomWhiskerLeft SSet.{v} (A ⨯ B) (prod.braiding A' B').hom =
      (β_ _ _).hom ≫ mapHom K B A B' A' ≫
        eHomWhiskerRight SSet.{v} (prod.braiding A B).hom (B' ⨯ A') := by
  let F := mapHom K A B A' B'
  let G := mapHom K B A B' A'
  apply BinaryFan.IsLimit.hom_ext (homIsLimit K (A ⨯ B) B' A')
  · change (F ≫ _) ≫ eHomWhiskerLeft SSet.{v} _ (prod.fst : B' ⨯ A' ⟶ B') =
      ((β_ _ _).hom ≫ G ≫ _) ≫ eHomWhiskerLeft SSet.{v} _ (prod.fst : B' ⨯ A' ⟶ B')
    rw [Category.assoc, ← eHomWhiskerLeft_comp, prod.braiding_hom, prod.lift_fst,
      (show F ≫ _ = _ from mapHom_snd K), Category.assoc, Category.assoc, ← eHom_whisker_exchange,
      ← Category.assoc G, (show G ≫ _ = _ from mapHom_fst K), Category.assoc,
      ← eHomWhiskerRight_comp, prod.braiding_hom, prod.lift_fst]
    simp
  · change (F ≫ _) ≫ eHomWhiskerLeft SSet.{v} _ (prod.snd : B' ⨯ A' ⟶ A') =
      ((β_ _ _).hom ≫ G ≫ _) ≫ eHomWhiskerLeft SSet.{v} _ (prod.snd : B' ⨯ A' ⟶ A')
    rw [Category.assoc, ← eHomWhiskerLeft_comp, prod.braiding_hom, prod.lift_snd,
      (show F ≫ _ = _ from mapHom_fst K), Category.assoc, Category.assoc, ← eHom_whisker_exchange,
      ← Category.assoc G, (show G ≫ _ = _ from mapHom_snd K), Category.assoc,
      ← eHomWhiskerRight_comp, prod.braiding_hom, prod.lift_snd]
    simp

private theorem fixedLeft_braiding (K : InfinityCosmos C) (B X E : C) :
    (fixedLeft K B).map X E ≫ eHomWhiskerLeft SSet.{v} (B ⨯ X) (prod.braiding B E).hom =
      (fixedRight K B).map X E ≫ eHomWhiskerRight SSet.{v} (prod.braiding B X).hom (E ⨯ B) := by
  let i := toUnit (sHom X E) ≫ eId SSet.{v} B
  have swap : lift i (𝟙 (sHom X E)) ≫ (β_ (sHom B B) (sHom X E)).hom = lift (𝟙 _) i := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  change (lift i (𝟙 _) ≫ mapHom K B X B E) ≫
      eHomWhiskerLeft SSet.{v} (B ⨯ X) (prod.braiding B E).hom =
    (lift (𝟙 _) i ≫ mapHom K X B E B) ≫
      eHomWhiskerRight SSet.{v} (prod.braiding B X).hom (E ⨯ B)
  rw [Category.assoc, mapHom_braiding, ← Category.assoc, swap, Category.assoc]

/-- Evaluation with the exponent on the left is obtained by swapping the factors. -/
def evalLeft : B ⨯ T.obj ⟶ D := (prod.braiding B T.obj).hom ≫ T.eval

/-- Precomposition by an isomorphism induces an isomorphism of simplicial homs. -/
def precomposeIso {S Z : C} (e : S ≅ Z) (D : C) : sHom Z D ≅ sHom S D where
  hom := eHomWhiskerRight SSet.{v} e.hom D
  inv := eHomWhiskerRight SSet.{v} e.inv D
  hom_inv_id := by rw [← eHomWhiskerRight_comp, Iso.inv_hom_id, eHomWhiskerRight_id]
  inv_hom_id := by rw [← eHomWhiskerRight_comp, Iso.hom_inv_id, eHomWhiskerRight_id]

/-- Transposition with the exponent on the left, via symmetry of the product. -/
def homIsoLeft (X : C) : sHom X T.obj ≅ sHom (B ⨯ X) D :=
  T.homIso X ≪≫ precomposeIso (prod.braiding B X) D

/-- The swapped comparison is the actual enriched action of multiplication
on the left followed by the swapped evaluation. -/
theorem homIsoLeft_hom (X : C) :
    (T.homIsoLeft X).hom =
      (fixedLeft K B).map X T.obj ≫ eHomWhiskerLeft SSet.{v} (B ⨯ X) T.evalLeft := by
  let R : sHom X T.obj ⟶ sHom (X ⨯ B) (T.obj ⨯ B) := (fixedRight K B).map X T.obj
  let L : sHom X T.obj ⟶ sHom (B ⨯ X) (B ⨯ T.obj) := (fixedLeft K B).map X T.obj
  have h : L ≫ eHomWhiskerLeft SSet.{v} _ (prod.braiding B T.obj).hom =
      R ≫ eHomWhiskerRight SSet.{v} (prod.braiding B X).hom _ :=
    fixedLeft_braiding K B X T.obj
  change (R ≫ eHomWhiskerLeft SSet.{v} (X ⨯ B) T.eval) ≫
      eHomWhiskerRight SSet.{v} (prod.braiding B X).hom D =
    L ≫ eHomWhiskerLeft SSet.{v} (B ⨯ X) T.evalLeft
  rw [evalLeft, eHomWhiskerLeft_comp, ← Category.assoc, h]
  simp only [Category.assoc, eHom_whisker_exchange]

/-- Evaluation commutes with precomposition by arbitrary simplices using
multiplication on the left. -/
theorem homIsoLeft_naturality :
    sHomComp Y X T.obj ≫ (T.homIsoLeft Y).hom =
      ((fixedLeft K B).map Y X ⊗ₘ (T.homIsoLeft X).hom) ≫ sHomComp (B ⨯ Y) (B ⨯ X) D := by
  rw [T.homIsoLeft_hom, T.homIsoLeft_hom]
  exact comparison_naturality (fixedLeft K B) T.evalLeft

/-- Transposition commutes with precomposition by arbitrary simplices using
multiplication on the left. -/
theorem homIsoLeft_inv_naturality :
    ((fixedLeft K B).map Y X ⊗ₘ 𝟙 _) ≫ sHomComp (B ⨯ Y) (B ⨯ X) D ≫ (T.homIsoLeft Y).inv =
      (𝟙 _ ⊗ₘ (T.homIsoLeft X).inv) ≫ sHomComp Y X T.obj :=
  inverse_naturality _ _ _ _ _ T.homIsoLeft_naturality

/-- A simplicial hom isomorphism induces an equivalence of ordinary homs. -/
def vertexEquiv {P Q R S : C} (i : sHom P Q ≅ sHom R S) :
    (P ⟶ Q) ≃ (R ⟶ S) :=
  (eHomEquiv SSet.{v}).trans (((Iso.refl _).homCongr i).trans (eHomEquiv SSet.{v}).symm)

/-- The two directions of transposition on ordinary maps. -/
def homEquiv (X : C) : (X ⟶ T.obj) ≃ (X ⨯ B ⟶ D) := vertexEquiv (T.homIso X)

/-- The two directions of transposition on ordinary maps with swapped product order. -/
def homEquivLeft (X : C) : (X ⟶ T.obj) ≃ (B ⨯ X ⟶ D) := vertexEquiv (T.homIsoLeft X)

omit [HasBinaryProducts C] in
private theorem evaluation_vertex (F : EnrichedFunctor SSet.{v} C C) {E : C}
    (f : X ⟶ E) (ev : F.obj E ⟶ D) :
    eHomEquiv SSet.{v} f ≫ (F.map X E ≫ eHomWhiskerLeft SSet.{v} (F.obj X) ev) =
      eHomEquiv SSet.{v} ((underlyingFunctor F).map f ≫ ev) := by
  let g : F.obj X ⟶ F.obj E := (underlyingFunctor F).map f
  have h : eHomEquiv SSet.{v} g = eHomEquiv SSet.{v} f ≫ F.map X E :=
    (eHomEquiv SSet.{v}).apply_symm_apply _
  change _ = eHomEquiv SSet.{v} (g ≫ ev)
  rw [← Category.assoc, ← h, eHomWhiskerLeft, eHomEquiv_comp, unitors_inv_equal,
    rightUnitor_inv_comp_tensorHom_assoc]

/-- The ordinary comparison is multiplication by the identity followed by evaluation. -/
theorem homEquiv_apply (f : X ⟶ T.obj) : T.homEquiv X f = prod.map f (𝟙 B) ≫ T.eval := by
  apply (eHomEquiv SSet.{v}).injective
  change eHomEquiv SSet.{v} ((eHomEquiv SSet.{v}).symm
    (𝟙 _ ≫ eHomEquiv SSet.{v} f ≫ (T.homIso X).hom)) = _
  rw [Equiv.apply_symm_apply, Category.id_comp]
  exact (evaluation_vertex (fixedRight K B) f T.eval).trans
    (congrArg (fun g ↦ eHomEquiv SSet.{v} (g ≫ T.eval)) (fixedRight_map K B f))

/-- The ordinary swapped comparison multiplies by the identity on the left
and applies the swapped evaluation. -/
theorem homEquivLeft_apply (f : X ⟶ T.obj) :
    T.homEquivLeft X f = prod.map (𝟙 B) f ≫ T.evalLeft := by
  apply (eHomEquiv SSet.{v}).injective
  change eHomEquiv SSet.{v} ((eHomEquiv SSet.{v}).symm
    (𝟙 _ ≫ eHomEquiv SSet.{v} f ≫ (T.homIsoLeft X).hom)) = _
  rw [Equiv.apply_symm_apply, Category.id_comp, T.homIsoLeft_hom]
  exact (evaluation_vertex (fixedLeft K B) f T.evalLeft).trans
    (congrArg (fun g ↦ eHomEquiv SSet.{v} (g ≫ T.evalLeft)) (fixedLeft_map K B f))

/-- An ordinary map is the transpose exactly when its evaluation recovers
the prescribed map. -/
theorem eq_homEquiv_symm_iff (f : X ⨯ B ⟶ D) (g : X ⟶ T.obj) :
    g = (T.homEquiv X).symm f ↔ prod.map g (𝟙 B) ≫ T.eval = f := by
  rw [← T.homEquiv_apply]
  exact (T.homEquiv X).eq_symm_apply

/-- Uniqueness of the ordinary transpose with swapped product order. -/
theorem eq_homEquivLeft_symm_iff (f : B ⨯ X ⟶ D) (g : X ⟶ T.obj) :
    g = (T.homEquivLeft X).symm f ↔ prod.map (𝟙 B) g ≫ T.evalLeft = f := by
  rw [← T.homEquivLeft_apply]
  exact (T.homEquivLeft X).eq_symm_apply

private theorem projection_comparison (K : InfinityCosmos C) (X B D : C) :
    exponentialComparison K (prod.fst : D ⨯ B ⟶ D) X =
      eHomWhiskerRight SSet.{v} (prod.fst : X ⨯ B ⟶ X) D := by
  change (lift _ _ ≫ mapHom K X B D B) ≫
    eHomWhiskerLeft SSet.{v} (X ⨯ B) (prod.fst : D ⨯ B ⟶ D) = _
  rw [Category.assoc, mapHom_fst, lift_fst_assoc, Category.id_comp]

/-- Any object is its own exponential by a terminal object, using the first
projection as evaluation. -/
def ofTerminal (K : InfinityCosmos C) (hB : IsTerminal B) (D : C) :
    SimplicialExponential K B D where
  obj := D
  eval := prod.fst
  isIso_comparison X := by
    rw [projection_comparison]
    let i : X ⨯ B ≅ X :=
      ⟨prod.fst, prod.lift (𝟙 X) (hB.from X), by
        apply prod.hom_ext
        · simp
        · apply hB.hom_ext, prod.lift_fst _ _⟩
    exact (precomposeIso i D).isIso_hom

/-- The terminal-power comparison is precomposition with the actual first projection. -/
theorem ofTerminal_homIso_hom (K : InfinityCosmos C) (hB : IsTerminal B) (D X : C) :
    ((ofTerminal K hB D).homIso X).hom = eHomWhiskerRight SSet.{v} (prod.fst : X ⨯ B ⟶ X) D :=
  projection_comparison K X B D

end SimplicialExponential

end

end LeanFormalizations.InfinityCosmos
