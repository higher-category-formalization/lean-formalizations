module

public import RiehlVerity.InfinityCosmos.RepresentationMaps
public import RiehlVerity.InfinityCosmos.AbsoluteLiftingAdjunction
public import RiehlVerity.InfinityCosmos.SmotheringEquivalences
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import all RiehlVerity.InfinityCosmos.CommaWeakUniversalProperty

/-!
# Naturality of transposition in a pair of specified adjunctions

Riehl–Verity, *Elements*, [Exercise 4.1.ii][rv]. Use the unit direction
of 4.1.1. The two horizontal maps are any representatives of the classes
of 3.5.11. The vertical maps are any realizations of the two units.
The mate calculation is made on the universal cell of the top left comma,
retaining the endpoint comparisons on both legs. The component test from
`CommaWeakUniversalProperty` detects equality after projecting to the
product. The smothering comparison then lifts the strict slice isomorphism.

[rv]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=118

Mathlib's [mate composition][mate] by Yuma Mizuno and Joël Riou is used
under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).

[mate]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L672-L702
-/

@[expose] public section

open CategoryTheory Bicategory Limits SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.TransposeMateSquare

open HomotopyTwoCategory AbsoluteLifting

noncomputable section

section

variable {L : Type*} [Bicategory L] {X A B : L}
    {f f' : B ⟶ A} {r r' : A ⟶ B}
    (a : Bicategory.Adjunction f r) (b : Bicategory.Adjunction f' r')
    {x : X ⟶ B} {y : X ⟶ A}

private theorem factor (φ : x ≫ f ⟶ y) :
    leftFactor (LeftLift.mk f a.unit) x y φ =
      (ρ_ x).hom ≫ (λ_ x).inv ≫
        mateEquiv (Bicategory.Adjunction.id X) a (φ ≫ (λ_ y).inv) := by
  rw [leftFactor, LeftLift.whisker_unit, mateEquiv_apply']
  change (x ◁ a.unit ≫ (α_ x f r).inv) ≫ φ ▷ r = _
  simp only [Bicategory.Adjunction.id]
  bicategory

/-- Precompose with α before transposition or postcompose with its mate afterwards.
The source retains the identity leg used in the comma construction. -/
theorem transpose (α : f' ⟶ f) (φ : x ≫ f ⟶ y) :
    leftFactor (LeftLift.mk f' b.unit) x y (x ◁ α ≫ φ) =
      leftFactor (LeftLift.mk f a.unit) x y φ ≫ y ◁ conjugateEquiv a b α := by
  rw [factor b, factor a, Category.assoc, Category.assoc, Category.assoc]
  exact congrArg (fun z ↦ (ρ_ x).hom ≫ (λ_ x).inv ≫ z)
    (mateEquiv_conjugateEquiv_vcomp (Bicategory.Adjunction.id X) a b (φ ≫ (λ_ y).inv) α)

private theorem postcompose {T : L} {u v : A ⟶ B} (β : u ⟶ v)
    {p : T ⟶ B} {q : T ⟶ A} (δ : p ≫ 𝟙 B ⟶ q ≫ u) :
    rightFactor (RightLift.mk u ((ρ_ u).hom ≫ β)) q p ((ρ_ p).inv ≫ δ) =
      δ ≫ q ◁ β := by
  rw [rightFactor, RightLift.whisker_counit]
  change ((ρ_ p).inv ≫ δ) ▷ 𝟙 B ≫ (α_ q u (𝟙 B)).hom ≫ q ◁ ((ρ_ u).hom ≫ β) = _
  bicategory

end

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B : D}
    (K : InfinityCosmos D) (f f' : B ⟶ A) (r r' : A ⟶ B)
    (a : Bicategory.Adjunction (ofHom f) (ofHom r))
    (b : Bicategory.Adjunction (ofHom f') (ofHom r')) (α : ofHom f' ⟶ ofHom f)

variable (l : CommaMap K f' (𝟙 A) (ofHom (commaP0 K f (𝟙 A))) (ofHom (commaP1 K f (𝟙 A))))
    (m : CommaMap K (𝟙 B) r' (ofHom (commaP0 K (𝟙 B) r)) (ofHom (commaP1 K (𝟙 B) r)))
    (s : CommaMap K (𝟙 B) r (ofHom (commaP0 K f (𝟙 A))) (ofHom (commaP1 K f (𝟙 A))))
    (t : CommaMap K (𝟙 B) r' (ofHom (commaP0 K f' (𝟙 A))) (ofHom (commaP1 K f' (𝟙 A))))
    (hl : RepresentationMaps.left K f' f α = Quotient.mk _ l)
    (hm : RepresentationMaps.right K r r' (conjugateEquiv a b α) = Quotient.mk _ m)
    (hs : leftCommaClassification K r (𝟙 B) f a.unit = Quotient.mk _ s)
    (ht : leftCommaClassification K r' (𝟙 B) f' b.unit = Quotient.mk _ t)

include hl hm hs ht in
/-- The square in 4.1.ii commutes up to a natural isomorphism with
identity components on both base projections, for any choices of the four maps. -/
theorem naturality :
    CommaFiberedIso K (𝟙 B) r' (ofHom (commaP0 K f (𝟙 A))) (ofHom (commaP1 K f (𝟙 A)))
      (leftLiftingCommaMapComp K r' (𝟙 B) f' l t)
      (rightLiftingCommaMapComp K (𝟙 B) r' r s m) := by
  have hm' : rightCommaClassification K (𝟙 B) r' r
      ((ρ_ (ofHom r)).hom ≫ conjugateEquiv a b α) = Quotient.mk _ m := hm
  apply (commaFiberedIso_iff_commaPastedCell_eq K (𝟙 B) r' _ _).mpr
  rw [leftLiftingCommaMapComp_pastedCell_of_realization K r' (𝟙 B) f' b.unit l t
        ((leftCommaClassification_eq_mk_iff K r' (𝟙 B) f' b.unit t).mp ht),
      rightLiftingCommaMapComp_pastedCell_of_realization K (𝟙 B) r' r _ s m
        ((rightCommaClassification_eq_mk_iff K (𝟙 B) r' r _ m).mp hm'),
      (RepresentationMaps.left_pasting K f' f α l).mp hl,
      (leftCommaClassification_eq_mk_iff K r (𝟙 B) f a.unit s).mp hs]
  refine Eq.trans ?_ (postcompose (conjugateEquiv a b α)
    (leftLiftingCommaCell K r (𝟙 B) f a.unit)).symm
  exact (congrArg (leftFactor (LeftLift.mk (ofHom f') b.unit) (ofHom (commaP0 K f (𝟙 A)))
    (ofHom (commaP1 K f (𝟙 A)))) (Category.assoc _ _ _)).trans
      (transpose a b α (leftRepresentationCell K f))

private theorem lift {Z : D} (p q : K.Slice Z) (F G : p ⟶ q)
    (e : ofHom F.left ≅ ofHom G.left)
    (he : e.hom ▷ ofHom q.projection = eqToHom
      (show ofHom F.left ≫ ofHom q.projection = ofHom G.left ≫ ofHom q.projection from
        (Slice.triangle F).trans (Slice.triangle G).symm)) :
    Nonempty (ofHom F ≅ ofHom G) := by
  have hi : e.inv ▷ ofHom q.projection = eqToHom
      (show ofHom G.left ≫ ofHom q.projection = ofHom F.left ≫ ofHom q.projection from
        (Slice.triangle G).trans (Slice.triangle F).symm) := by
    let U := Bicategory.postcomp (of p.left) (ofHom q.projection)
    exact congrArg Iso.inv (show U.mapIso e =
        eqToIso (show U.obj (ofHom F.left) = U.obj (ofHom G.left) from
          (Slice.triangle F).trans (Slice.triangle G).symm) from Iso.ext he)
  let i : Slice.asMap (ofHom F) ≅ Slice.asMap (ofHom G) :=
    { hom := ⟨e.hom, he⟩
      inv := ⟨e.inv, hi⟩
      hom_inv_id := StrictSlice.cell_ext e.hom_inv_id
      inv_hom_id := StrictSlice.cell_ext e.inv_hom_id }
  obtain ⟨j, _⟩ := (Slice.comparisonTwoFunctor_isSmothering K Z).2.2.exists_iso
    (f := ofHom F) (g := ofHom G) i
  exact ⟨j⟩

private theorem component {L : Type*} [Bicategory L] [Strict L]
    {X Y Z W : L} {c d : X ⟶ Y} (u : Y ⟶ Z) (v : Z ⟶ W) (δ : c ⟶ d)
    (h : c ≫ u = d ≫ u) (j : c ≫ u ≫ v = d ≫ u ≫ v)
    (e : δ ▷ (u ≫ v) = eqToHom j) :
    δ ▷ u ▷ v = eqToHom h ▷ v := by
  rw [whiskerRight_comp, Strict.associator_eqToIso, Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv] at e
  rw [eqToHom_whiskerRight]
  apply (cancel_epi (eqToHom (Strict.assoc c u v).symm)).mp
  apply (cancel_mono (eqToHom (Strict.assoc d u v))).mp
  rw [Category.assoc, e, eqToHom_trans, eqToHom_trans]

include hl hm hs ht in
/-- The natural isomorphism in the homotopy 2-category of the enriched
slice over A × B, between the actual composites. -/
theorem square :
    Nonempty
      (ofHom (leftLiftingCommaSliceHomOfRealization K (𝟙 A) f' f l) ≫
          ofHom (leftLiftingCommaSliceHomOfRealization K r' (𝟙 B) f' t) ≅
        ofHom (leftLiftingCommaSliceHomOfRealization K r (𝟙 B) f s) ≫
          ofHom (rightLiftingCommaSliceHomOfRealization K (𝟙 B) r' r m)) := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  obtain ⟨e, h₀, h₁⟩ := naturality K f f' r r' a b α l m s t hl hm hs ht
  let F := leftLiftingCommaSliceHomOfRealization K (𝟙 A) f' f l ≫
    leftLiftingCommaSliceHomOfRealization K r' (𝟙 B) f' t
  let G := leftLiftingCommaSliceHomOfRealization K r (𝟙 B) f s ≫
    rightLiftingCommaSliceHomOfRealization K (𝟙 B) r' r m
  refine lift K _ _ F G e ?_
  apply (product_twoCell_components K A B _ _).injective
  refine Prod.ext ?_ ?_
  · exact component _ _ e.hom _ _ h₁
  · exact component _ _ e.hom _ _ h₀

/-- Both vertical maps in the square really are transposing equivalences.
Here the comparison is given by the specified unit, with no change of adjunction. -/
theorem transposing (hs : leftCommaClassification K r (𝟙 B) f a.unit = Quotient.mk _ s) :
    ∃ e : Bicategory.Equivalence (of (leftRepresentation K f)) (of (rightRepresentation K r)),
      e.hom = ofHom (leftLiftingCommaSliceHomOfRealization K r (𝟙 B) f s) :=
  (isAbsKan_iff_leftCommaEquivalence K r (𝟙 B) f a.unit s hs).mp ⟨a.isAbsoluteLeftKanLift⟩

/-- Exercise 4.1.ii with no representatives assumed. Choose the horizontal
maps in the prescribed classes and the transpositions classified by the units. -/
theorem exists_square :
    ∃ (l : CommaMap K f' (𝟙 A) (ofHom (commaP0 K f (𝟙 A))) (ofHom (commaP1 K f (𝟙 A))))
      (m : CommaMap K (𝟙 B) r' (ofHom (commaP0 K (𝟙 B) r)) (ofHom (commaP1 K (𝟙 B) r)))
      (e : Bicategory.Equivalence (of (leftRepresentation K f)) (of (rightRepresentation K r)))
      (e' : Bicategory.Equivalence (of (leftRepresentation K f')) (of (rightRepresentation K r'))),
      RepresentationMaps.left K f' f α = Quotient.mk _ l ∧
      RepresentationMaps.right K r r' (conjugateEquiv a b α) = Quotient.mk _ m ∧
      e.hom = ofHom (leftLiftingCommaSliceHom K r (𝟙 B) f a.unit) ∧
      e'.hom = ofHom (leftLiftingCommaSliceHom K r' (𝟙 B) f' b.unit) ∧
      Nonempty (ofHom (leftLiftingCommaSliceHomOfRealization K (𝟙 A) f' f l) ≫ e'.hom ≅
        e.hom ≫ ofHom (rightLiftingCommaSliceHomOfRealization K (𝟙 B) r' r m)) := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep (RepresentationMaps.left K f' f α)
  obtain ⟨m, hm⟩ := Quotient.exists_rep (RepresentationMaps.right K r r' (conjugateEquiv a b α))
  let s := leftLiftingCommaMap K r (𝟙 B) f a.unit
  let t := leftLiftingCommaMap K r' (𝟙 B) f' b.unit
  have hs := leftCommaClassification_apply K r (𝟙 B) f a.unit
  have ht := leftCommaClassification_apply K r' (𝟙 B) f' b.unit
  obtain ⟨e, he⟩ := transposing K f r a s hs
  obtain ⟨e', he'⟩ := transposing K f' r' b t ht
  refine ⟨l, m, e, e', hl.symm, hm.symm, he, he', ?_⟩
  rw [he, he']
  exact square K f f' r r' a b α l m s t hl.symm hm.symm hs ht

end

end LeanFormalizations.InfinityCosmos.TransposeMateSquare
