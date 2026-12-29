module

public import RiehlVerity.InfinityCosmos.ConeAdjunction
public import RiehlVerity.InfinityCosmos.CommaFiberedTransport
public import RiehlVerity.InfinityCosmos.FiberedEquivalence
public import RiehlVerity.Quasicategories.FatJoinNormalForm
import LeanFormalizations.Quasicategories.TwoPointShapes
import all RiehlVerity.InfinityCosmos.GeneralizedAdjunction
import all RiehlVerity.InfinityCosmos.SpanGluing

/-!
# Ordinary cone and cocone comma squares

[Elements, Corollary 4.2.8](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=121),
pp. 107–108. The paired inclusion is monic. Thus joint restriction
is an isofibration after identifying the cotensor of the coproduct
with a product. Reflect the equivalences of 4.2.6 over this product,
transport the comma cells and pull back the same comparisons.

For cones take x = d and y = id in the last clause of `Presents`.
For cocones take x = id and y = d. The two ordered products are
D × A and A × D respectively. The proof uses the restriction lemma
of SpanGluing and the slice pullback comparisons of GeneralizedAdjunction.

Mathlib [binary fans](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryFan.lean#L138)
and [coproduct maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L166-L222)
by Kim Morrison and Bhavik Mehta (copyright 2019 Kim Morrison).
[Boundary inclusions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.lean#L178)
by Johan Commelin, Kim Morrison and Adam Topaz (copyright 2021 Kim Morrison).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory Limits Bicategory SimplicialCategory SSet MonoidalCategory
open scoped Simplicial
universe v u
namespace LeanFormalizations.InfinityCosmos.ConeComma
open LeanFormalizations.Quasicategories HomotopyTwoCategory FatConeComparison

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (J : SSet.{v}) (A : C)

private theorem endpoints_mono :
    Mono (coprod.desc (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ 0) :
      (Δ[0] : SSet.{v}) ⨿ Δ[0] ⟶ Δ[1]) := by
  let h : (Δ[0] : SSet.{v}) ⨿ Δ[0] ⟶ ∂Δ[1] :=
    coprod.desc (boundary.ι 1) (boundary.ι 0)
  have : Mono h := by
    let t : (∂Δ[1] : SSet.{v}) ⟶ Δ[0] ⨿ Δ[0] := (TwoPoint.mark (X := (Δ[0] : SSet.{v}) ⨿ Δ[0]) coprod.inl coprod.inr).hom
    apply mono_of_mono_fac (show h ≫ t = 𝟙 _ from ?_)
    apply coprod.hom_ext <;> unfold h
    · rw [coprod.inl_desc_assoc, Category.comp_id]
      exact TwoPoint.src_mark.{v} coprod.inl coprod.inr
    · rw [coprod.inr_desc_assoc, Category.comp_id]
      exact TwoPoint.tgt_mark.{v} coprod.inl coprod.inr
  have w : h ≫ (boundary 1).ι =
      coprod.desc (stdSimplex.δ.{v} (1 : Fin 2)) (stdSimplex.δ 0) := by
    apply coprod.hom_ext <;> simp [h]
  rw [← w]
  infer_instance

private theorem joint (X Y : SSet.{v}) :
    Mono (coprod.desc (simplicialJoinInl X Y) (simplicialJoinInr X Y)) := by
  have := endpoints_mono.{v}
  exact (isPullback_simplicialJoin_endpoints X Y).mono_fst_of_mono

private theorem pair {I W : SSet.{v}} (S : SimplicialCotensor I A)
    (T : SimplicialCotensor J A) (i : I ⟶ W) (j : J ⟶ W) [Mono (coprod.desc i j)]
    [HasBinaryProduct T.obj S.obj] :
    K.isofibrations (prod.lift ((K.cotensor W A).restrict T j)
      ((K.cotensor W A).restrict S i)) := by
  let U := K.cotensor (I ⨿ J) A
  let p := U.restrict T coprod.inr
  let q := U.restrict S coprod.inl
  let lift (s : BinaryFan T.obj S.obj) := (U.homEquiv s.pt).symm
    (coprod.desc (S.homEquiv s.pt s.snd) (T.homEquiv s.pt s.fst))
  have lim : IsLimit (BinaryFan.mk p q) := by
    refine BinaryFan.isLimitMk lift ?_ ?_ ?_
    · intro s
      apply (T.homEquiv s.pt).injective
      rw [SpanGluing.apply_restrict]
      simp only [lift, Equiv.apply_symm_apply, coprod.inr_desc]
    · intro s
      apply (S.homEquiv s.pt).injective
      rw [SpanGluing.apply_restrict]
      simp only [lift, Equiv.apply_symm_apply, coprod.inl_desc]
    · intro s m hp hq
      apply (U.homEquiv s.pt).injective
      simp only [lift, Equiv.apply_symm_apply]
      apply coprod.hom_ext
      · rw [coprod.inl_desc, ← SpanGluing.apply_restrict S, hq]
      · rw [coprod.inr_desc, ← SpanGluing.apply_restrict T, hp]
  let e := lim.conePointUniqueUpToIso (limit.isLimit (Limits.pair T.obj S.obj))
  let k := (K.cotensor W A).restrict U (coprod.desc i j)
  have w : k ≫ e.hom =
      prod.lift ((K.cotensor W A).restrict T j) ((K.cotensor W A).restrict S i) := by
    change k ≫ prod.lift p q = _
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, ← SimplicialCotensor.restrict_comp,
        coprod.inr_desc]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← SimplicialCotensor.restrict_comp,
        coprod.inl_desc]
  rw [← w]
  exact K.isofibration_comp (K.isofibration_cotensor_restrict A (coprod.desc i j))
    (K.isofibration_of_isIso e.hom)

/-- One comma comparison over the ordered pair of projections. The cell
is induced by the forward map. Every strict reindexing of the two legs
uses that same map, with the displayed pullback and a fibered equivalence. -/
def Presents {H B D E : C} (f : B ⟶ H) (g : D ⟶ H) (p : E ⟶ B) (q : E ⟶ D) : Prop :=
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  ∃ (hp : K.isofibrations (prod.lift q p))
    (e : Bicategory.Equivalence (of (Slice.mk (prod.lift q p) hp))
      (of (Slice.mk (commaProjection K f g) (isofibration_commaProjection K f g))))
    (φ : ofHom (p ≫ f) ⟶ ofHom (q ≫ g)),
    Arrow.mk φ = Arrow.mk (ofHom e.hom.left ◁ commaCell K f g) ∧ IsWeakCommaCone φ ∧
    ∀ {X Y : C} (f' : Y ⟶ H) (g' : X ⟶ H) (x : X ⟶ D) (y : Y ⟶ B)
      (hx : g' ≫ 𝟙 H = x ≫ g) (hy : f' ≫ 𝟙 H = y ≫ f),
      ∃ (s : K.Slice (X ⨯ Y)) (h : s.left ⟶ E),
        IsPullback h s.projection (prod.lift q p) (prod.map x y) ∧
        ∃ d : Bicategory.Equivalence (of s)
            (of (Slice.mk (commaProjection K f' g') (isofibration_commaProjection K f' g'))),
          d.hom.left ≫ commaMap K f' g' f g x (𝟙 H) y hx hy = h ≫ e.hom.left

private theorem present {H B D E : C} {f : B ⟶ H} {g : D ⟶ H} {p : E ⟶ B} {q : E ⟶ D}
    (e : Bicategory.Equivalence (of E) (of (comma K f g)))
    (w : e.hom ≫ ofHom (commaP0 K f g) = ofHom p)
    (v : e.hom ≫ ofHom (commaP1 K f g) = ofHom q)
    (hp : let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
          K.isofibrations (prod.lift q p)) :
    Presents K f g p q := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  let P := Slice.mk (prod.lift q p) hp
  let Q := Slice.mk (commaProjection K f g) (isofibration_commaProjection K f g)
  have t : (show E ⟶ comma K f g from e.hom) ≫ commaProjection K f g = prod.lift q p := by
    rw [commaProjection_eq_prod_lift, prod.comp_lift]
    exact congrArg₂ prod.lift v w
  let k : P ⟶ Q := Slice.homMk e.hom t
  let inv : of Q.left ⟶ of P.left := e.inv
  have η : 𝟙 (of P.left) ≅ ofHom k.left ≫ inv := e.unit
  have ε : inv ≫ ofHom k.left ≅ 𝟙 (of Q.left) := e.counit
  obtain ⟨_, u, _⟩ := Slice.reflectsEquivalence k (g := inv) η ε
  obtain ⟨φ, wφ, hφ⟩ := commaFiberedTransport K (f := f) (g := g) (e₀ := p) (e₁ := q) hp u
  refine ⟨hp, u, φ, wφ, hφ, ?_⟩
  intro X Y f' g' x y hx hy
  let R := Slice.mk (commaProjection K f' g') (isofibration_commaProjection K f' g')
  let b := prod.map x y
  let S := Slice.reindexObj K b P
  have hs := Slice.reindex_isPullback K b P
  refine ⟨S, Slice.reindexFst K b P, hs, ?_⟩
  exact GeneralizedAdjunction.pull K (p := P) (q := Q) (s := S) (t := R) b _ _ hs
    (GeneralizedAdjunction.square K f' g' f g x y hx hy) u

private def point : pt.{v} ≅ Δ[0] :=
  CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀

/-- The left cone with its summit at the source of the comma cell. -/
theorem cone :
    Presents K (K.cotensor J A).diagonal (𝟙 _)
      ((K.cotensor (simplicialJoin Δ[0] J) A).restrict (SimplicialCotensor.unit A) (coneVertex J))
      ((K.cotensor (simplicialJoin Δ[0] J) A).restrict (K.cotensor J A) (simplicialJoinInr Δ[0] J)) := by
  obtain ⟨e, h, k⟩ := ConeAdjunction.coneEndpoints K A (Iso.refl (simplicialJoin Δ[0] J))
  rw [Iso.refl_hom, Category.comp_id] at h k
  refine present K e k h ?_
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  have : Mono (coprod.desc (coneVertex J) (simplicialJoinInr Δ[0] J)) := by
    have := joint (Δ[0] : SSet.{v}) J
    have m : Mono ((coprod.mapIso point (Iso.refl J)).hom ≫
        coprod.desc (simplicialJoinInl Δ[0] J) (simplicialJoinInr Δ[0] J)) := inferInstance
    change Mono (coprod.map point.hom (𝟙 J) ≫ _) at m
    rw [coprod.map_desc, Category.id_comp] at m
    exact m
  exact pair K J A (SimplicialCotensor.unit A) (K.cotensor J A) _ _

/-- The right cone with its summit at the target of the comma cell. -/
theorem cocone :
    Presents K (𝟙 _) (K.cotensor J A).diagonal
      ((K.cotensor (simplicialJoin J Δ[0]) A).restrict (K.cotensor J A) (simplicialJoinInl J Δ[0]))
      ((K.cotensor (simplicialJoin J Δ[0]) A).restrict (SimplicialCotensor.unit A) (coconeVertex J)) := by
  obtain ⟨e, h, k⟩ := ConeAdjunction.coconeEndpoints K A (Iso.refl (simplicialJoin J Δ[0]))
  rw [Iso.refl_hom, Category.comp_id] at h k
  refine present K e h k ?_
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  have : Mono (coprod.desc (simplicialJoinInl J Δ[0]) (coconeVertex J)) := by
    have := joint J (Δ[0] : SSet.{v})
    have m : Mono ((coprod.mapIso (Iso.refl J) point).hom ≫
        coprod.desc (simplicialJoinInl J Δ[0]) (simplicialJoinInr J Δ[0])) := inferInstance
    change Mono (coprod.map (𝟙 J) point.hom ≫ _) at m
    rw [coprod.map_desc, Category.id_comp] at m
    exact m
  exact pair K _ A (K.cotensor J A) (SimplicialCotensor.unit A) _ _

end LeanFormalizations.InfinityCosmos.ConeComma
