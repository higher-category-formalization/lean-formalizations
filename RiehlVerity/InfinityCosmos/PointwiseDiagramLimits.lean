module

public import RiehlVerity.InfinityCosmos.CosmologicalDiagramLimits
import all RiehlVerity.InfinityCosmos.CosmologicalDiagramLimits
public import RiehlVerity.InfinityCosmos.DirectLimitTransposition
public import RiehlVerity.InfinityCosmos.InternalHomCosmological
public import RiehlVerity.InfinityCosmos.ExternalFullyFaithfulReflection

/-!
# Pointwise limits of families in functor ∞-categories

Riehl–Verity, [Elements, Exercise 4.3.i and footnote 5](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=131).
Use preservation by the two cosmological power functors. Identify their
underlying maps on the family and apex separately. Keep the interchange
isomorphism on the diagram and compare with any other specified limit
by an isomorphism respecting the cones, as needed in 4.4.12.

For internal indexing as in 2.3.1, the mixed case uses enriched naturality
of the constant diagram map. For two internal indices, uncurry twice and
permute the factors. Both calculations identify the powered diagonal.

Mathlib [right lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean)
and [uniqueness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean)
by Yuma Mizuno (copyright 2023),
[products](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean)
by Kim Morrison and Bhavik Mehta (copyright 2019 Kim Morrison),
[enriched composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean)
by Joël Riou (copyright 2024),
[arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean)
by Markus Himmel (copyright 2020),
[projection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/StructuredArrow/Basic.lean)
by Adam Topaz and Kim Morrison (copyright 2021 Kim Morrison), and
[functors on isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L483)
by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright 2017 Kim Morrison). Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Bicategory SimplicialCategory Enriched

universe v u

namespace LeanFormalizations.InfinityCosmos.PointwiseDiagramLimits

open HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (J W : SSet.{v}) {A D : C}

private theorem compareCone {X Y Z : HomotopyTwoCategory C} {f : Y ⟶ Z}
    {d d' : X ⟶ Z} {l l' : X ⟶ Y} {ρ : l ≫ f ⟶ d}
    (H : Nonempty (RightLift.IsAbsKan (RightLift.mk l ρ)))
    (hd : d = d') (hl : l = l') :
    ∃ σ : l' ≫ f ⟶ d', Nonempty (RightLift.IsAbsKan (RightLift.mk l' σ)) ∧
      Arrow.mk σ = Arrow.mk ρ ∧ ∀ (r : X ⟶ Y) (τ : r ≫ f ⟶ d'),
        Nonempty (RightLift.IsAbsKan (RightLift.mk r τ)) →
          ∃ e : l' ≅ r, e.hom ▷ f ≫ τ = σ := by
  subst d' l'
  refine ⟨ρ, H, rfl, fun r τ G ↦ ?_⟩
  obtain ⟨h⟩ := H
  obtain ⟨k⟩ := G
  let i := RightLift.IsKan.uniqueUpToIso h.isKan k.isKan
  exact ⟨(CostructuredArrow.proj (postcomp X f) d).mapIso i, RightLift.w i.hom⟩

section Simplicial

open DiagramLimits

variable (d : D ⟶ (K.cotensor J A).obj) (l : D ⟶ A)
    {ρ : ofHom l ≫ constant K J A ⟶ ofHom d}
    (H : IsLimit K J A (ofHom d) (ofHom l) ρ)

include H

/-- A simplicial set W. The lifted cone on D^W has apex given by actual
postcomposition with l and compares with every other limiting cone. -/
theorem cotensor :
    let X := (K.cotensor W D).obj
    let Y := (K.cotensor W A).obj
    let F := cotensorCosmological K W
    let dW := ofHom ((K.cotensor W D).postcompose (K.cotensor W (K.cotensor J A).obj) d) ≫
      ofHom (F.cotensorIso J A).hom
    let lW := ofHom ((K.cotensor W D).postcompose (K.cotensor W A) l)
    ∃ σ, IsLimit K J Y dW lW σ ∧ Arrow.mk σ = Arrow.mk (F.mapLimitCone J A ρ) ∧
      ∀ (r : of X ⟶ of Y) (τ : r ≫ constant K J Y ⟶ dW), IsLimit K J Y dW r τ →
        ∃ e : lW ≅ r, e.hom ▷ constant K J Y ≫ τ = σ := by
  intro X Y F dW lW
  have hd : F.mapLimitDiagram J A (ofHom d) = dW :=
    congrArg (fun k ↦ ofHom k ≫ ofHom (F.cotensorIso J A).hom)
      (SimplicialCotensor.enriched_map (K.cotensor W) d)
  have hl : ofHom ((underlyingFunctor F.enriched).map l) = lW :=
    congrArg ofHom (SimplicialCotensor.enriched_map (K.cotensor W) l)
  exact compareCone (f := constant K J Y) (F.isLimit_mapLimitCone J A H) hd hl

/-- An internal exponent B in a cartesian closed cosmos. Both powered
maps are the actual transposes of postcomposition. -/
theorem exponential [Limits.HasBinaryProducts C] (S : CartesianClosed K) (B : C) :
    let X := (S.exponential B D).obj
    let Y := (S.exponential B A).obj
    let F := S.fixedExponentCosmological B
    let dB := ofHom ((S.exponential B D).action (S.exponential B (K.cotensor J A).obj)
      (𝟙 B) d) ≫ ofHom (F.cotensorIso J A).hom
    let lB := ofHom ((S.exponential B D).action (S.exponential B A) (𝟙 B) l)
    ∃ σ, IsLimit K J Y dB lB σ ∧ Arrow.mk σ = Arrow.mk (F.mapLimitCone J A ρ) ∧
      ∀ (r : of X ⟶ of Y) (τ : r ≫ constant K J Y ⟶ dB), IsLimit K J Y dB r τ →
        ∃ e : lB ≅ r, e.hom ▷ constant K J Y ≫ τ = σ := by
  intro X Y F dB lB
  have hd : F.mapLimitDiagram J A (ofHom d) = dB :=
    congrArg (fun k ↦ ofHom k ≫ ofHom (F.cotensorIso J A).hom)
      (SimplicialExponential.fixedExponent_map (S.exponential B) d)
  have hl : ofHom ((underlyingFunctor F.enriched).map l) = lB :=
    congrArg ofHom (SimplicialExponential.fixedExponent_map (S.exponential B) l)
  exact compareCone (f := constant K J Y) (F.isLimit_mapLimitCone J A H) hd hl

end Simplicial

open Limits InternalDiagramRestriction InternalConeRestriction
  InternalFullyFaithfulReflection

section Internal

variable [HasBinaryProducts C] {K : InfinityCosmos C} (S : CartesianClosed K)
    {T : C} (hT : IsTerminal T) (I B : C)

set_option backward.isDefEq.respectTransparency false in
private theorem mixed (A : C) :
    (K.cotensor W A).postcompose (K.cotensor W (diagrams S I A)) (constant S hT I A) =
    constant S hT I (K.cotensor W A).obj ≫
      ((S.fixedExponentCosmological I).cotensorIso W A).hom := by
  apply ((K.cotensor W (diagrams S I A)).homEquiv _).injective
  have e := (S.fixedExponentCosmological I).cotensorIso_homEquiv_hom W A
  rw [SimplicialCotensor.homEquiv_apply] at e
  rw [SimplicialCotensor.homEquiv_apply, SimplicialCotensor.eval_postcompose,
    SimplicialCotensor.homEquiv_apply, eHomWhiskerRight_comp, ← Category.assoc]
  erw [e]
  rw [Category.assoc]
  exact congrArg ((K.cotensor W A).eval ≫ ·)
    (constant_power_enriched S hT I (K.cotensor W A).obj A).symm

-- Double uncurrying remembers which of the two variables is outermost.
private noncomputable def uncurry (X A : C) :
    (X ⟶ diagrams S B (diagrams S I A)) ≃ ((X ⨯ B) ⨯ I ⟶ A) :=
  ((S.exponential B (diagrams S I A)).homEquiv X).trans
    ((S.exponential I A).homEquiv (X ⨯ B))

private noncomputable def switch (X I B : C) : (X ⨯ I) ⨯ B ⟶ (X ⨯ B) ⨯ I :=
  prod.lift (prod.lift (prod.fst ≫ prod.fst) prod.snd) (prod.fst ≫ prod.snd)

private theorem natural {X Y : C} (u : X ⟶ Y) (v : Y ⟶ diagrams S B (diagrams S I A)) :
    uncurry S I B X A (u ≫ v) =
      prod.map (prod.map u (𝟙 B)) (𝟙 I) ≫ uncurry S I B Y A v := by
  simp only [uncurry, Equiv.trans_apply, SimplicialExponential.homEquiv_apply,
    prod.map_map_assoc, Category.comp_id]

private noncomputable def exchange (A : C) :
    diagrams S B (diagrams S I A) ⟶ diagrams S I (diagrams S B A) :=
  (uncurry S B I _ A).symm (switch _ I B ≫ uncurry S I B _ A (𝟙 _))

private theorem exchange_eval {X : C} (u : X ⟶ diagrams S B (diagrams S I A)) :
    uncurry S B I X A (u ≫ exchange S I B A) = switch X I B ≫ uncurry S I B X A u := by
  have h : prod.map (prod.map u (𝟙 I)) (𝟙 B) ≫ switch _ I B =
      switch X I B ≫ prod.map (prod.map u (𝟙 B)) (𝟙 I) := by
    ext <;> simp [switch]
  rw [natural, exchange, Equiv.apply_symm_apply, ← Category.assoc, h, Category.assoc,
    ← natural, Category.comp_id]

private theorem twice (A : C) :
    exchange S I B A ≫ exchange S B I A = 𝟙 _ := by
  apply (uncurry S I B _ A).injective
  have h (X : C) : switch X B I ≫ switch X I B = 𝟙 _ := by
    ext <;> simp [switch]
  rw [exchange_eval]
  conv_lhs =>
    rhs
    rw [← Category.id_comp (exchange S I B A), exchange_eval]
  rw [← Category.assoc, h, Category.id_comp]

private theorem constant_exchange (A : C) :
    powerMap S B (constant S hT I A) ≫ exchange S I B A =
      constant S hT I (diagrams S B A) := by
  have hc {X : C} (v : X ⟶ A) :
      (S.exponential I A).homEquiv X (v ≫ constant S hT I A) = prod.fst ≫ v :=
    constant_evaluate S hT I A v
  have he : (S.exponential I (diagrams S B A)).homEquiv _
      (constant S hT I (diagrams S B A)) = prod.fst := by
    simpa using constant_evaluate S hT I (diagrams S B A) (𝟙 _)
  have hp : powerMap S B (constant S hT I A) =
      (S.exponential B A).action (S.exponential B (diagrams S I A)) (𝟙 B) (constant S hT I A) :=
    SimplicialExponential.fixedExponent_map (S.exponential B) _
  apply (uncurry S B I _ A).injective
  rw [exchange_eval, uncurry, uncurry, Equiv.trans_apply, Equiv.trans_apply, he,
    hp,
    (S.exponential B (diagrams S I A)).homEquiv_apply, SimplicialExponential.action_evaluate,
    prod.map_id_id, Category.id_comp, hc, SimplicialExponential.homEquiv_apply]
  rw [← Category.assoc]
  congr 1
  ext <;> simp [switch]

variable (d : D ⟶ diagrams S I A) (l : D ⟶ A)
    {ρ : ofHom l ≫ constant₂ S hT I A ⟶ ofHom d}
    (H : InternalConeRestriction.IsLimit S hT ρ)

include H

set_option backward.isDefEq.respectTransparency false in
private theorem internalPower (F : CosmologicalFunctor K K)
    (e : F.enriched.obj (diagrams S I A) ≅ diagrams S I (F.enriched.obj A))
    (he : (underlyingFunctor F.enriched).map (constant S hT I A) ≫ e.hom =
      constant S hT I (F.enriched.obj A))
    {d' : F.enriched.obj D ⟶ F.enriched.obj (diagrams S I A)}
    {l' : F.enriched.obj D ⟶ F.enriched.obj A}
    (hd : (underlyingFunctor F.enriched).map d = d')
    (hl : (underlyingFunctor F.enriched).map l = l') :
    ∃ σ : ofHom l' ≫ constant₂ S hT I (F.enriched.obj A) ⟶ ofHom d' ≫ ofHom e.hom,
      InternalConeRestriction.IsLimit S hT σ ∧
      Arrow.mk σ = Arrow.mk (F.mapRightLiftingCell (constant S hT I A) d l ρ ▷ ofHom e.hom) ∧
      ∀ (r : of (F.enriched.obj D) ⟶ of (F.enriched.obj A))
        (τ : r ≫ constant₂ S hT I (F.enriched.obj A) ⟶ ofHom d' ≫ ofHom e.hom),
        InternalConeRestriction.IsLimit S hT τ →
          ∃ i : ofHom l' ≅ r, i.hom ▷ constant₂ S hT I (F.enriched.obj A) ≫ τ = σ := by
  have ff (X : HomotopyTwoCategory C) : (postcomp X (ofHom e.hom)).FullyFaithful := by
    let := isEquivalence_postcomp K (IsRepresentableEquivalence.of_isIso e.hom) X
    exact Functor.FullyFaithful.ofFullyFaithful _
  have w := CosmologicalFunctor.isAbsKan_rightLift_postcompose
    (RightLift.mk _ (F.mapRightLiftingCell (constant S hT I A) d l ρ)) (ofHom e.hom) ff
    (f' := constant₂ S hT I (F.enriched.obj A)) (congrArg ofHom he)
    (F.mapRightLifting_isAbsKan (constant S hT I A) d l ρ H)
  obtain ⟨σ, P, E, U⟩ := compareCone w (congrArg (fun k ↦ ofHom k ≫ ofHom e.hom) hd)
    (congrArg ofHom hl)
  refine ⟨σ, P, E.trans ?_, U⟩
  simp only [whiskerLeft_eqToHom, Strict.associator_eqToIso, eqToIso.inv,
    Arrow.arrow_mk_eqToHom_comp]
  rfl

/-- Internal diagram shape I and simplicial power W. Interchange is
the inverse cotensor comparison for exponentiation by I. -/
theorem internalCotensor :
    let X := (K.cotensor W D).obj
    let Y := (K.cotensor W A).obj
    let F := cotensorCosmological K W
    let e := ((S.fixedExponentCosmological I).cotensorIso W A).symm
    let dW := ofHom ((K.cotensor W D).postcompose (K.cotensor W (diagrams S I A)) d) ≫
      ofHom e.hom
    let lW := ofHom ((K.cotensor W D).postcompose (K.cotensor W A) l)
    ∃ σ : lW ≫ constant₂ S hT I Y ⟶ dW, InternalConeRestriction.IsLimit S hT σ ∧
      Arrow.mk σ = Arrow.mk (F.mapRightLiftingCell (constant S hT I A) d l ρ ▷ ofHom e.hom) ∧
      ∀ (r : of X ⟶ of Y) (τ : r ≫ constant₂ S hT I Y ⟶ dW),
        InternalConeRestriction.IsLimit S hT τ →
          ∃ i : lW ≅ r, i.hom ▷ constant₂ S hT I Y ≫ τ = σ := by
  intro X Y F e dW lW
  have he : (underlyingFunctor F.enriched).map (constant S hT I A) ≫ e.hom =
      constant S hT I Y := by
    apply (cancel_mono e.inv).mp
    erw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact (SimplicialCotensor.enriched_map (K.cotensor W) _).trans (mixed W S hT I A)
  exact internalPower S hT I d l H F e he
    (SimplicialCotensor.enriched_map (K.cotensor W) d)
    (SimplicialCotensor.enriched_map (K.cotensor W) l)

/-- Internal shape I and internal power B. Characterize the interchange
isomorphism on all generalized elements by evaluating twice. The two
evaluations differ by the permutation (x, i, b) ↦ (x, b, i). -/
theorem internalExponential :
    ∃ e : diagrams S B (diagrams S I A) ≅ diagrams S I (diagrams S B A),
      (∀ (X : C) (u : X ⟶ diagrams S B (diagrams S I A)),
        (S.exponential B A).homEquiv (X ⨯ I)
            ((S.exponential I (diagrams S B A)).homEquiv X (u ≫ e.hom)) =
          prod.lift (prod.lift (prod.fst ≫ prod.fst) prod.snd) (prod.fst ≫ prod.snd) ≫
            (S.exponential I A).homEquiv (X ⨯ B)
              ((S.exponential B (diagrams S I A)).homEquiv X u)) ∧
      let X := diagrams S B D
      let Y := diagrams S B A
      let F := S.fixedExponentCosmological B
      let dB := powerMap₂ S B d ≫ ofHom e.hom
      let lB := powerMap₂ S B l
      ∃ σ : lB ≫ constant₂ S hT I Y ⟶ dB, InternalConeRestriction.IsLimit S hT σ ∧
        Arrow.mk σ = Arrow.mk (F.mapRightLiftingCell (constant S hT I A) d l ρ ▷ ofHom e.hom) ∧
        ∀ (r : of X ⟶ of Y) (τ : r ≫ constant₂ S hT I Y ⟶ dB),
          InternalConeRestriction.IsLimit S hT τ →
            ∃ i : lB ≅ r, i.hom ▷ constant₂ S hT I Y ≫ τ = σ := by
  let e : diagrams S B (diagrams S I A) ≅ diagrams S I (diagrams S B A) :=
    ⟨exchange S I B A, exchange S B I A, twice S I B A, twice S B I A⟩
  refine ⟨e, fun _ u ↦ exchange_eval S I B u, ?_⟩
  exact internalPower S hT I d l H (S.fixedExponentCosmological B) e
    (constant_exchange S hT I B A) (d' := powerMap S B d) (l' := powerMap S B l) rfl rfl

end Internal
end LeanFormalizations.InfinityCosmos.PointwiseDiagramLimits
