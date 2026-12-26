module

public import RiehlVerity.InfinityCosmos.ArrowEndpointPair

/-!
# Comma ∞-categories

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Definition 3.4.1 and (3.4.2)–(3.4.3), pp. 76–77](https://math.jhu.edu/~eriehl/elements.pdf#page=90).
The comma object for `f : B ⟶ A` and `g : C ⟶ A` pulls back the interval cotensor's
ordered endpoint pair along `g × f`. The comma 2-cell restricts the generic arrow from the
composite with `f` to the composite with `g`. The universal property classifies actual maps
from the simplicial interval into the functor space of the parameter object and `A`.

The proof uses Mathlib's
[conical limits](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalLimits.lean#L51-L58),
[conical pullbacks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalPullbacks.lean#L25-L32)
and [conical terminal objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalTerminal.lean#L22-L33)
by Dagur Asgeirsson, Jon Eugster and Emily Riehl (copyright (c) 2025 Jon Eugster).
The [chosen pullback and its projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L85-L117)
are by Kim Morrison, Markus Himmel, Bhavik Mehta, Andrew Yang, Emily Riehl and Calle Sönne
(copyright (c) 2018 Kim Morrison).
[Pullback squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L49-L64),
[their universal property](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L105-L127),
[their construction from a chosen pullback](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L151-L154)
and [their symmetry](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L355-L361)
are by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison).
[Binary product projections, lifts and extensionality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L55-L104),
[binary product maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L126-L156)
and the [chosen terminal object](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Terminal.lean#L96-L104)
are by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison).
[Left whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L61-L67)
is by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno).
[Morphisms induced by equalities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L36-L45)
are by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).
[Equality of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L134-L143)
is by Markus Himmel (copyright (c) 2020 Markus Himmel).
[Identifying maps with vertices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialCategory/Basic.lean#L63-L66)
is by Joël Riou (copyright (c) 2024 Joël Riou).
[Vertices of the standard simplex](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L236-L242)
are by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright (c) 2021 Kim Morrison).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Enriched Limits SimplicialCategory SSet
open scoped Bicategory Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

noncomputable section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B C : D}
variable (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A)

private abbrev commaBaseMap :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    C ⨯ B ⟶ A ⨯ A :=
  letI : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  prod.map g f

private abbrev commaEndpoints (A : D) :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    (K.cotensor Δ[1] A).obj ⟶ A ⨯ A :=
  letI : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  prod.lift ((K.cotensor Δ[1] A).intervalEndpoint 1) ((K.cotensor Δ[1] A).intervalEndpoint 0)

private abbrev commaHasPullback : HasPullback (commaEndpoints K A) (commaBaseMap K f g) :=
  (K.pullback (commaEndpoints K A) (commaBaseMap K f g)
    (K.isofibration_intervalEndpointPair_of_cosmos A)).toHasLimit

/-- The comma ∞-category, obtained by restricting the ordered endpoint pair along `g × f`. -/
def comma : D :=
  letI := commaHasPullback K f g
  Limits.pullback (commaEndpoints K A) (commaBaseMap K f g)

/-- The map from the comma object to the interval cotensor. -/
def commaToInterval : comma K f g ⟶ (K.cotensor Δ[1] A).obj :=
  letI := commaHasPullback K f g
  pullback.fst (commaEndpoints K A) (commaBaseMap K f g)

/-- The projection of the comma object to the ordered product `C × B`. -/
def commaProjection :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    comma K f g ⟶ C ⨯ B :=
  letI := commaHasPullback K f g
  pullback.snd (commaEndpoints K A) (commaBaseMap K f g)

/-- The square defining the comma ∞-category is a pullback. -/
theorem comma_isPullback :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    IsPullback (commaProjection K f g) (commaToInterval K f g) (prod.map g f)
      (prod.lift ((K.cotensor Δ[1] A).intervalEndpoint 1) ((K.cotensor Δ[1] A).intervalEndpoint 0)) := by
  let := commaHasPullback K f g
  exact (IsPullback.of_hasPullback (commaEndpoints K A) (commaBaseMap K f g)).flip

/-- The projection from the comma object to `C × B` is an isofibration. -/
theorem isofibration_commaProjection : K.isofibrations (commaProjection K f g) :=
  K.isofibration_of_isPullback (comma_isPullback K f g).flip
    (K.isofibration_intervalEndpointPair_of_cosmos A)

/-- The domain projection of the comma object. -/
def commaP0 : comma K f g ⟶ B :=
  letI : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  commaProjection K f g ≫ prod.snd

/-- The codomain projection of the comma object. -/
def commaP1 : comma K f g ⟶ C :=
  letI : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  commaProjection K f g ≫ prod.fst

/-- The projection to the base product is the ordered pair of the two comma projections. -/
theorem commaProjection_eq_prod_lift :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    commaProjection K f g = prod.lift (commaP1 K f g) (commaP0 K f g) := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  apply prod.hom_ext
  · rw [prod.lift_fst, commaP1]
  · rw [prod.lift_snd, commaP0]

/-- The restricted generic arrow has source `f` applied to the domain projection. -/
@[reassoc]
theorem commaToInterval_endpoint_zero :
    commaToInterval K f g ≫ (K.cotensor Δ[1] A).intervalEndpoint 0 = commaP0 K f g ≫ f := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  simpa only [Category.assoc, prod.map_snd, prod.lift_snd, commaP0] using
    congrArg (fun h ↦ h ≫ (prod.snd : A ⨯ A ⟶ A)) (comma_isPullback K f g).w.symm

/-- The restricted generic arrow has target `g` applied to the codomain projection. -/
@[reassoc]
theorem commaToInterval_endpoint_one :
    commaToInterval K f g ≫ (K.cotensor Δ[1] A).intervalEndpoint 1 = commaP1 K f g ≫ g := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  simpa only [Category.assoc, prod.map_fst, prod.lift_fst, commaP1] using
    congrArg (fun h ↦ h ≫ (prod.fst : A ⨯ A ⟶ A)) (comma_isPullback K f g).w.symm

/-- The canonical 2-cell of the comma cone, from `f` after `p₀` to `g` after `p₁`. -/
def commaCell : ofHom (commaP0 K f g ≫ f) ⟶ ofHom (commaP1 K f g ≫ g) :=
  eqToHom (congrArg ofHom (commaToInterval_endpoint_zero K f g).symm) ≫
    (ofHom (commaToInterval K f g) ◁ K.genericArrow A) ≫
    eqToHom (congrArg ofHom (commaToInterval_endpoint_one K f g))

/-- The comma 2-cell is the restriction of the generic arrow, with the endpoint identifications. -/
theorem commaCell_eq_whiskerLeft_genericArrow :
    Arrow.mk (commaCell K f g) = Arrow.mk (ofHom (commaToInterval K f g) ◁ K.genericArrow A) :=
  (Arrow.mk_eq_mk_iff _ _).mpr
    ⟨congrArg ofHom (commaToInterval_endpoint_zero K f g).symm,
      congrArg ofHom (commaToInterval_endpoint_one K f g).symm, rfl⟩

/-- A domain map, codomain map, and actual simplicial arrow between their composites with `f`
and `g`. -/
@[ext]
structure CommaFamily (X : D) where
  /-- The domain map. -/
  b : X ⟶ B
  /-- The codomain map. -/
  c : X ⟶ C
  /-- The actual simplicial arrow in the functor space. -/
  arrow : (Δ[1] : SSet.{v}) ⟶ sHom X A
  /-- Vertex zero is the composite of the domain map with `f`. -/
  source : arrow.app _ (stdSimplex.obj₀Equiv.symm 0) = homEquiv' X A (b ≫ f)
  /-- Vertex one is the composite of the codomain map with `g`. -/
  target : arrow.app _ (stdSimplex.obj₀Equiv.symm 1) = homEquiv' X A (c ≫ g)

private def commaFamilyOfHom {X : D} (h : X ⟶ comma K f g) : CommaFamily f g X where
  b := h ≫ commaP0 K f g
  c := h ≫ commaP1 K f g
  arrow := (K.cotensor Δ[1] A).homEquiv X (h ≫ commaToInterval K f g)
  source := by
    rw [SimplicialCotensor.homEquiv_app_interval_vertex, Category.assoc, Category.assoc,
      commaToInterval_endpoint_zero]
  target := by
    rw [SimplicialCotensor.homEquiv_app_interval_vertex, Category.assoc, Category.assoc,
      commaToInterval_endpoint_one]

private def commaHomOfFamily {X : D} (d : CommaFamily f g X) : X ⟶ comma K f g := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  let T := K.cotensor Δ[1] A
  let a := (T.homEquiv X).symm d.arrow
  have h₀ : a ≫ T.intervalEndpoint 0 = d.b ≫ f := by
    apply (homEquiv' X A).injective
    rw [← T.homEquiv_app_interval_vertex, Equiv.apply_symm_apply]
    exact d.source
  have h₁ : a ≫ T.intervalEndpoint 1 = d.c ≫ g := by
    apply (homEquiv' X A).injective
    rw [← T.homEquiv_app_interval_vertex, Equiv.apply_symm_apply]
    exact d.target
  refine (comma_isPullback K f g).lift (prod.lift d.c d.b) a ?_
  apply prod.hom_ext
  · simpa only [Category.assoc, prod.map_fst, prod.lift_fst, prod.lift_fst_assoc] using h₁.symm
  · simpa only [Category.assoc, prod.map_snd, prod.lift_snd, prod.lift_snd_assoc] using h₀.symm

/-- Maps into the comma ∞-category classify actual simplicial arrows with the specified endpoints. -/
def commaHomEquiv (X : D) : (X ⟶ comma K f g) ≃ CommaFamily f g X where
  toFun := commaFamilyOfHom K f g
  invFun := commaHomOfFamily K f g
  left_inv h := by
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    apply (comma_isPullback K f g).hom_ext
    · rw [commaHomOfFamily, IsPullback.lift_fst]
      apply prod.hom_ext <;>
        simp only [commaFamilyOfHom, commaP0, commaP1, prod.lift_fst, prod.lift_snd, Category.assoc]
    · rw [commaHomOfFamily, IsPullback.lift_snd]
      exact Equiv.symm_apply_apply _ _
  right_inv d := by
    ext
    · simp only [commaFamilyOfHom, commaP0, ← Category.assoc, commaHomOfFamily,
        IsPullback.lift_fst, prod.lift_snd]
    · simp only [commaFamilyOfHom, commaP1, ← Category.assoc, commaHomOfFamily,
        IsPullback.lift_fst, prod.lift_fst]
    · simp only [commaFamilyOfHom, commaHomOfFamily, IsPullback.lift_snd, Equiv.apply_symm_apply]

/-- The domain map classified by a map to the comma object is its endpoint at zero. -/
@[simp]
theorem commaHomEquiv_apply_b {X : D} (h : X ⟶ comma K f g) :
    (commaHomEquiv K f g X h).b = h ≫ commaP0 K f g := by rfl

/-- The codomain map classified by a map to the comma object is its endpoint at one. -/
@[simp]
theorem commaHomEquiv_apply_c {X : D} (h : X ⟶ comma K f g) :
    (commaHomEquiv K f g X h).c = h ≫ commaP1 K f g := by rfl

/-- The classified simplicial arrow is the family of the induced map to the interval cotensor. -/
@[simp]
theorem commaHomEquiv_apply_arrow {X : D} (h : X ⟶ comma K f g) :
    (commaHomEquiv K f g X h).arrow =
      (K.cotensor Δ[1] A).homEquiv X (h ≫ commaToInterval K f g) := by rfl

/-- An element of the comma ∞-category consists of elements of `B` and `C` and an actual arrow
from the image of the former under `f` to the image of the latter under `g`. -/
def commaElementEquiv :
    let : HasConicalTerminal SSet.{v} D := K.terminal
    (⊤_ D ⟶ comma K f g) ≃ CommaFamily f g (⊤_ D) :=
  let : HasConicalTerminal SSet.{v} D := K.terminal
  commaHomEquiv K f g _

end

end LeanFormalizations.InfinityCosmos
