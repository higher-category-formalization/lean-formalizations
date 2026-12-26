module

public import LeanFormalizations.InfinityCosmos.AdjunctionTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposeHomotopy
import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.InnerAnodyneRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

/-!
# Prescribing the identity value of the transpose homotopy

At a = u and b = identity in [A2 §§2–3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#2-the-maps-through-the-triangles)
the value of ρ at the identity has a prefix from the right unit. Keep the
specified right-unit and α prisms when constructing the homotopy on L.

Use the two halves of the unit square to give two Λ³₁ horns over L.
Prescribe their fillings at identity before extending. The first comes
from a tetrahedron over the whole right-unit path and the second is a
degeneracy of α. The remaining faces 023 share a spine. Compare them
relative to the prescribed composite of prisms at the identity.

We use Mathlib’s [horn diagrams](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean)
by Joël Riou and Nick Ward and [pushout products](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/PushoutProduct.lean)
by Jack McKoen (Apache-2.0).
-/

public section

open CategoryTheory SimplicialCategory SSet Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose

open HomotopyTwoCategory Quasicategories

noncomputable section

section Relative

variable {T Q R A B : SSet.{v}}

private theorem atVertex_eq (i : Δ[0] ⟶ T) (d : A ⊗ T ⟶ Q) (a : A ⟶ Q) :
    atVertex i d = a ↔ A ◁ i ≫ d = fst _ _ ≫ a := by
  constructor
  · rintro rfl
    rw [atVertex, ← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id,
      ← Category.assoc (fst _ _) (stdSimplex.isTerminalObj₀.from _),
      stdSimplex.isTerminalObj₀.hom_ext (fst A Δ[0] ≫ stdSimplex.isTerminalObj₀.from A) (snd A Δ[0])]
    congr 1
  · intro h
    rw [atVertex, ← CartesianMonoidalCategory.lift_whiskerLeft_assoc, h,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

private theorem extendAt [Q.Quasicategory] {j : A ⟶ B} (hj : innerAnodyneExtensions j)
    (i : Δ[0] ⟶ T) (h : A ⊗ T ⟶ Q) (d : B ⟶ Q) (e : atVertex i h = j ≫ d) :
    ∃ D : B ⊗ T ⟶ Q, j ▷ T ≫ D = h ∧ atVertex i D = d := by
  have sq : CommSq (curry (fst B Δ[0] ≫ d)) i ((pre j).app Q) (curry h) := by
    constructor
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, uncurry_natural_left, uncurry_curry,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, (atVertex_eq _ _ _).mp e]
  have := hj.rlp_pre (Q := Q) i (show Mono i from ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
  refine ⟨uncurry sq.lift, ?_, (atVertex_eq _ _ _).mpr ?_⟩
  · rw [← uncurry_pre_app, sq.fac_right, uncurry_curry]
  · rw [← uncurry_natural_left, sq.fac_left, uncurry_curry]

private theorem fillAt [Q.Quasicategory] (i : Δ[0] ⟶ T)
    (a b c : Δ[2] ⊗ T ⟶ Q)
    (h₁₂ : stdSimplex.δ 2 ▷ T ≫ a = stdSimplex.δ 0 ▷ T ≫ c)
    (h₁₃ : stdSimplex.δ 1 ▷ T ≫ a = stdSimplex.δ 0 ▷ T ≫ b)
    (h₀₁ : stdSimplex.δ 2 ▷ T ≫ b = stdSimplex.δ 2 ▷ T ≫ c)
    (d : Δ[3] ⟶ Q)
    (e₀ : stdSimplex.δ 0 ≫ d = atVertex i a)
    (e₂ : stdSimplex.δ 2 ≫ d = atVertex i b)
    (e₃ : stdSimplex.δ 3 ≫ d = atVertex i c) :
    ∃ D : Δ[3] ⊗ T ⟶ Q, stdSimplex.δ 0 ▷ T ≫ D = a ∧
      stdSimplex.δ 2 ▷ T ≫ D = b ∧ stdSimplex.δ 3 ▷ T ≫ D = c ∧ atVertex i D = d := by
  obtain ⟨h, ha, hb, hc⟩ := horn₃₁.exists_desc (transpose a) (transpose b) (transpose c)
    (by rw [transpose_pre, transpose_pre, h₁₂]) (by rw [transpose_pre, transpose_pre, h₁₃])
    (by rw [transpose_pre, transpose_pre, h₀₁])
  let q := (β_ Λ[3, 1].toSSet T).hom ≫ uncurry h
  have side {j : Fin 4} {hj : j ≠ 1} {t : Δ[2] ⊗ T ⟶ Q}
      (e : horn.ι 1 j hj ≫ h = transpose t) : horn.ι 1 j hj ▷ T ≫ q = t := by
    unfold q
    rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, e,
      transpose, uncurry_curry, SymmetricCategory.symmetry_assoc]
  have eq : atVertex i q = (horn 3 1).ι ≫ d := by
    apply horn.hom_ext'
    intro j hj
    rw [atVertex_pre, ← Category.assoc (horn.ι 1 j hj) (horn 3 1).ι, horn.ι_ι]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 2 ∨ j = 3 := by revert j; decide
    · rw [side ha, e₀]
    · rw [side hb, e₂]
    · rw [side hc, e₃]
  obtain ⟨D, hd, hi⟩ := extendAt
    (innerAnodyneExtensions.horn_ι (n := 3) (i := 1) (by decide) (by decide)) i q d eq
  have face {j : Fin 4} {hj : j ≠ 1} {t : Δ[2] ⊗ T ⟶ Q}
      (e : horn.ι 1 j hj ≫ h = transpose t) : stdSimplex.δ j ▷ T ≫ D = t := by
    rw [← side e, ← hd, ← Category.assoc, ← comp_whiskerRight, horn.ι_ι]
  exact ⟨D, face ha, face hb, face hc, hi⟩

/-- Extend a pointwise prescribed path between two lifts over the same base. -/
private theorem cylinderAt {p : Q ⟶ R} (hp : (MorphismProperty.monomorphisms SSet).rlp p)
    (i : Δ[0] ⟶ T) (f g : T ⟶ Q) (h : Δ[1] ⟶ Q)
    (e : f ≫ p = g ≫ p)
    (h₀ : stdSimplex.δ 1 ≫ h = i ≫ f) (h₁ : stdSimplex.δ 0 ≫ h = i ≫ g)
    (he : h ≫ p = stdSimplex.isTerminalObj₀.from Δ[1] ≫ i ≫ g ≫ p) :
    ∃ H : T ⊗ Δ[1] ⟶ Q, SSet.ι₀ ≫ H = f ∧ SSet.ι₁ ≫ H = g ∧
      i ▷ Δ[1] ≫ H = snd _ _ ≫ h ∧ H ≫ p = fst _ _ ≫ g ≫ p := by
  let S := Subcomplex.range i
  let pp := Subcomplex.unionProd.pushoutObjObj S (boundary 1)
  let b := boundaryOneFamily f g
  have hs : S.ι = stdSimplex.isTerminalObj₀.from _ ≫ i := by
    apply (cancel_epi (Subcomplex.toRange i)).1
    rw [Subcomplex.toRange_ι, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (Subcomplex.toRange i ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
  have h0 : S.ι ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ h := by
    rw [hs, Category.assoc, ← h₀, ← Category.assoc, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have h1 : S.ι ≫ g = SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ h := by
    rw [hs, Category.assoc, ← h₁, ← Category.assoc, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have compat : S.ι ▷ (∂Δ[1] : SSet.{v}) ≫ b =
      S.toSSet ◁ (boundary 1).ι ≫ snd _ _ ≫ h := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, z⟩
    let j : Fin 2 := (stdSimplex.asOrderHom z.1) 0
    have hz : z = boundaryEndpointSimplex j := boundaryOne_is_endpoint z
    change (boundaryOneFamily f g).app d (S.ι.app d a, z) = h.app d z.1
    rw [hz, boundaryOneFamily_app_endpoint]
    obtain hj | hj : j = 0 ∨ j = 1 := by omega
    · rw [hj]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h0 d) a
    · rw [hj]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 d) a
  let top := pp.isPushout.desc b (snd _ _ ≫ h) compat
  have sq : CommSq top pp.ι p (fst _ _ ≫ g ≫ p) := ⟨by
    apply pp.isPushout.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨a, z⟩
      change p.app d (if stdSimplex.asOrderHom z.1 0 = 0 then f.app d a else g.app d a) =
        p.app d (g.app d a)
      split
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app e d) a
      · rfl
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι]
      change (snd _ _ ≫ h) ≫ p = S.ι ▷ Δ[1] ≫ fst _ _ ≫ g ≫ p
      rw [Category.assoc, he, CartesianMonoidalCategory.whiskerRight_fst_assoc, hs,
        Category.assoc, ← Category.assoc, ← Category.assoc (fst _ _) _ (i ≫ _),
        stdSimplex.isTerminalObj₀.hom_ext (snd _ _ ≫ _) (fst _ _ ≫ _)]⟩
  have hm : Mono pp.ι := inferInstanceAs (Mono (S.unionProd (boundary 1)).ι)
  obtain ⟨F⟩ := ((hp _ hm).sq_hasLift sq).exists_lift
  have hb : T ◁ (boundary 1).ι ≫ F.l = b := by
    change ((curriedTensor SSet.{v}).obj T).map _ ≫ F.l = b
    rw [← pp.inl_ι, Category.assoc, F.fac_left, pp.isPushout.inl_desc]
  have ht : S.ι ▷ Δ[1] ≫ F.l = snd _ _ ≫ h := by
    change ((curriedTensor SSet.{v}).map S.ι).app Δ[1] ≫ F.l = _
    rw [← pp.inr_ι, Category.assoc, F.fac_left, pp.isPushout.inr_desc]
  have ends (j : Fin 2) :
      lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ F.l =
        if j = 0 then f else g := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    let z : (T ⊗ (∂Δ[1] : SSet.{v})).obj d := (a, boundaryEndpointSimplex j)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hb d) z).trans
      (boundaryOneFamily_app_endpoint f g j a)
  refine ⟨F.l, ends 0, ends 1, ?_, F.fac_right⟩
  conv_lhs => lhs; lhs; rw [← Subcomplex.toRange_ι i]
  rw [comp_whiskerRight, Category.assoc, ht, CartesianMonoidalCategory.whiskerRight_snd_assoc]

private abbrev restrictSpine (Q : SSet.{v}) := (pre (horn 2 1).ι).app Q

private theorem spine_pre {d : Δ[2] ⊗ T ⟶ Q} {e : Δ[2] ⊗ A ⟶ Q} (j : T ⟶ A)
    (h₂ : stdSimplex.δ 2 ▷ T ≫ d = Δ[1] ◁ j ≫ stdSimplex.δ 2 ▷ A ≫ e)
    (h₀ : stdSimplex.δ 0 ▷ T ≫ d = Δ[1] ◁ j ≫ stdSimplex.δ 0 ▷ A ≫ e) :
    curry d ≫ restrictSpine Q = j ≫ curry e ≫ restrictSpine Q := by
  rw [← Category.assoc, ← curry_natural_left]
  apply spine_eq <;> rw [← whisker_exchange_assoc]
  · exact h₂
  · exact h₀

private theorem spine_of {W : T ⟶ (ihom Δ[2]).obj Q} {e : Δ[2] ⊗ A ⟶ Q} (k : T ⟶ A)
    (h : W ≫ restrictSpine Q = k ≫ curry e ≫ restrictSpine Q) (j : Fin 3) (hj : j ≠ 1) :
    stdSimplex.δ j ▷ T ≫ uncurry W = Δ[1] ◁ k ≫ stdSimplex.δ j ▷ A ≫ e := by
  have hs := congrArg uncurry h
  rw [restrictSpine, uncurry_pre_app, uncurry_natural_left, uncurry_pre_app, uncurry_curry] at hs
  have t := congrArg (horn.ι 1 j hj ▷ T ≫ ·) hs
  rwa [← Category.assoc, ← comp_whiskerRight, horn.ι_ι, ← whisker_exchange_assoc,
    ← Category.assoc (horn.ι 1 j hj ▷ A), ← comp_whiskerRight, horn.ι_ι] at t

open TransposePathTransport

variable {x y z : Q _⦋0⦌}

private theorem compareAt [Q.Quasicategory] (i : Δ[0] ⟶ T)
    (d e : Δ[2] ⊗ T ⟶ Q) (f g : T ⟶ cylinderMappingFiber x z)
    (h₂ : stdSimplex.δ 2 ▷ T ≫ d = stdSimplex.δ 2 ▷ T ≫ e)
    (h₀ : stdSimplex.δ 0 ▷ T ≫ d = stdSimplex.δ 0 ▷ T ≫ e)
    (hd : stdSimplex.δ 1 ▷ T ≫ d = run f) (he : stdSimplex.δ 1 ▷ T ≫ e = run g)
    (ha : leftCylinderEndpoint 0 T ≫ stdSimplex.δ 2 ▷ T ≫ e = SSet.const x)
    (hb : leftCylinderEndpoint 1 T ≫ stdSimplex.δ 0 ▷ T ≫ e = SSet.const z)
    (J : Δ[2] ⊗ Δ[1] ⟶ Q) (l : Δ[1] ⟶ cylinderMappingFiber x z)
    (j₀ : Δ[2] ◁ stdSimplex.δ 1 ≫ J = Δ[2] ◁ i ≫ d)
    (j₁ : Δ[2] ◁ stdSimplex.δ 0 ≫ J = Δ[2] ◁ i ≫ e)
    (js : curry J ≫ restrictSpine Q =
      stdSimplex.isTerminalObj₀.from _ ≫ i ≫ curry e ≫ restrictSpine Q)
    (jl : stdSimplex.δ 1 ▷ _ ≫ J = run l) :
    ∃ ρ : SSet.Homotopy f g, point l = i ≫ family ρ := by
  have hp : (MorphismProperty.monomorphisms SSet.{v}).rlp (restrictSpine Q) :=
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).rlp_pre
  obtain ⟨W, w₀, w₁, wi, hw⟩ := cylinderAt hp i _ _ (curry J) (spine_eq h₂ h₀)
    (by rw [← curry_natural_left, j₀, curry_natural_left])
    (by rw [← curry_natural_left, j₁, curry_natural_left]) js
  obtain ⟨c, hc⟩ := comparePrism d e f g hd he ha hb (uncurry W)
    (by rw [← uncurry_natural_left, w₀, uncurry_curry])
    (by rw [← uncurry_natural_left, w₁, uncurry_curry]) (spine_of _ hw)
  have h : i ▷ Δ[1] ≫ c.homotopy.h = snd _ _ ≫ l := by
    apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    change run _ = run _
    rw [run_naturality, run_naturality, ← c.diagonal, hc, ← jl,
      whisker_exchange_assoc, ← uncurry_natural_left, wi, uncurry_natural_left, uncurry_curry,
      ← whisker_exchange_assoc]
  refine ⟨c.homotopy, ?_⟩
  rw [family, point, ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc, h]
  congr 1

/-- Compose two triangle prisms over a fixed spine, keeping the resulting
2-simplex on their diagonals. -/
private theorem composePrisms [Q.Quasicategory] (a : Q.Edge x y) (b : Q.Edge y z)
    (F G : Δ[2] ⊗ Δ[1] ⟶ Q) (l r : Δ[1] ⟶ cylinderMappingFiber x z)
    (f₂ : stdSimplex.δ 2 ▷ _ ≫ F = fixed _ a)
    (f₀ : stdSimplex.δ 0 ▷ _ ≫ F = fixed _ b)
    (g₂ : stdSimplex.δ 2 ▷ _ ≫ G = fixed _ a)
    (g₀ : stdSimplex.δ 0 ▷ _ ≫ G = fixed _ b)
    (fl : stdSimplex.δ 1 ▷ _ ≫ F = run l) (gr : stdSimplex.δ 1 ▷ _ ≫ G = run r)
    (h : Δ[2] ◁ stdSimplex.δ 0 ≫ F = Δ[2] ◁ stdSimplex.δ 1 ≫ G) :
    ∃ (J : Δ[2] ⊗ Δ[1] ⟶ Q) (t : Δ[2] ⟶ cylinderMappingFiber x z),
      Δ[2] ◁ stdSimplex.δ 1 ≫ J = Δ[2] ◁ stdSimplex.δ 1 ≫ F ∧
      Δ[2] ◁ stdSimplex.δ 0 ≫ J = Δ[2] ◁ stdSimplex.δ 0 ≫ G ∧
      stdSimplex.δ 2 ▷ _ ≫ J = fixed _ a ∧ stdSimplex.δ 0 ▷ _ ≫ J = fixed _ b ∧
      stdSimplex.δ 1 ▷ _ ≫ J = run (stdSimplex.δ 1 ≫ t) ∧
      stdSimplex.δ 2 ≫ t = l ∧ stdSimplex.δ 0 ≫ t = r := by
  let q := restrictSpine Q
  have hp : (MorphismProperty.monomorphisms SSet.{v}).rlp q :=
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).rlp_pre
  have hh : stdSimplex.δ 0 ≫ curry F = stdSimplex.δ 1 ≫ curry G := by
    rw [← curry_natural_left, ← curry_natural_left, h]
  obtain ⟨w, u, v⟩ := horn₂₁.isPushout.exists_desc _ _ hh
  let k := stdSimplex.σ (0 : Fin 2)
  have const (i : Fin 3) : curry G ≫ q = (stdSimplex.δ i ≫ k) ≫ curry G ≫ q := by
    apply spine_pre
    · rw [g₂, fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [g₀, fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  have sq : CommSq w (horn 2 1).ι q (k ≫ curry G ≫ q) := by
    constructor
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, u, ← Category.assoc horn₂₁.ι₀₁, horn.ι_ι, ← Category.assoc]
      exact (spine_eq (f₂.trans g₂.symm) (f₀.trans g₀.symm)).trans (const 2)
    · rw [← Category.assoc, v, ← Category.assoc horn₂₁.ι₁₂, horn.ι_ι, ← Category.assoc]
      exact const 0
  have := hp (horn 2 1).ι (show Mono _ from inferInstance)
  let W := uncurry sq.lift
  have side (i : Fin 3) (hi : i ≠ 1) (D : Δ[2] ⊗ Δ[1] ⟶ Q)
      (hw : horn.ι 1 i hi ≫ w = curry D) : Δ[2] ◁ stdSimplex.δ i ≫ W = D := by
    unfold W
    rw [← uncurry_natural_left, ← horn.ι_ι 1 i hi, Category.assoc, sq.fac_left, hw, uncurry_curry]
  have w₂ := side 2 (by decide) F u
  have w₀ := side 0 (by decide) G v
  have ha : stdSimplex.δ 2 ▷ _ ≫ W = fixed _ a := by
    unfold W
    rw [spine_of k sq.fac_right 2 (by decide), g₂, fixed,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  have hb : stdSimplex.δ 0 ▷ _ ≫ W = fixed _ b := by
    unfold W
    rw [spine_of k sq.fac_right 0 (by decide), g₀, fixed,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  obtain ⟨t, ht⟩ := exists_diagonal (fixed_start _ a) (fixed_end _ b) W ha hb
  refine ⟨Δ[2] ◁ stdSimplex.δ 1 ≫ W, t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← w₂, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc,
      dsimp% stdSimplex.δ_comp_δ_self (n := 0) (i := 1)]
  · rw [← w₀, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc,
      dsimp% stdSimplex.δ_comp_δ (n := 0) (i := 0) (j := 0) (by simp)]
  · rw [← whisker_exchange_assoc, ha, fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · rw [← whisker_exchange_assoc, hb, fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · rw [← whisker_exchange_assoc, ht, run_naturality]
  · apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    change run _ = run _
    rw [run_naturality, ← ht, whisker_exchange_assoc, w₂, fl]
  · apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    change run _ = run _
    rw [run_naturality, ← ht, whisker_exchange_assoc, w₀, gr]

end Relative

section Faces

variable {T Q : SSet.{v}} {x y : Q _⦋0⦌}

private theorem missing (D : Δ[3] ⊗ T ⟶ Q) :
    (stdSimplex.δ 2 ▷ T ≫ stdSimplex.δ 1 ▷ T ≫ D =
      stdSimplex.δ 1 ▷ T ≫ stdSimplex.δ 3 ▷ T ≫ D) ∧
    (stdSimplex.δ 0 ▷ T ≫ stdSimplex.δ 1 ▷ T ≫ D =
      stdSimplex.δ 0 ▷ T ≫ stdSimplex.δ 0 ▷ T ≫ D) ∧
    (stdSimplex.δ 1 ▷ T ≫ stdSimplex.δ 1 ▷ T ≫ D =
      stdSimplex.δ 1 ▷ T ≫ stdSimplex.δ 2 ▷ T ≫ D) := by
  simp only [← Category.assoc, ← comp_whiskerRight]
  have p := stdSimplex.{v}.δ_comp_δ (show (1 : Fin 3) ≤ 2 by decide)
  have q := stdSimplex.{v}.δ_comp_δ (show (0 : Fin 3) ≤ 0 by decide)
  have r := stdSimplex.{v}.δ_comp_δ (show (1 : Fin 3) ≤ 1 by decide)
  rw [show (2 : Fin 3).succ = 3 by decide, show (1 : Fin 3).castSucc = 1 by decide] at p
  rw [show (0 : Fin 3).succ = 1 by decide, show (0 : Fin 3).castSucc = 0 by decide] at q
  rw [show (1 : Fin 3).succ = 2 by decide, show (1 : Fin 3).castSucc = 1 by decide] at r
  rw [p, q, r]
  exact ⟨rfl, rfl, rfl⟩

private theorem fixed_id (x : Q _⦋0⦌) (T : SSet.{v}) :
    fixed T (Edge.id x) = SSet.const x := by
  rw [fixed, Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.comp_const]

private theorem evalConst {A : SSet.{v}} (w : Δ[0] ⟶ T) (a : A ⟶ Q) :
    atVertex w (fst _ _ ≫ a) = a := by
  rw [atVertex, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

private theorem evalSide {A : SSet.{v}} (i : Δ[0] ⟶ T) (d : A ⊗ T ⟶ Q) :
    fst _ _ ≫ atVertex i d = A ◁ i ≫ d :=
  ((atVertex_eq i d _).mp rfl).symm

private theorem evalNat {A B : SSet.{v}} (i : Δ[0] ⟶ T) (k : T ⟶ B) (d : A ⊗ B ⟶ Q) :
    atVertex i (A ◁ k ≫ d) = atVertex (i ≫ k) d := by
  rw [atVertex, atVertex, CartesianMonoidalCategory.lift_whiskerLeft_assoc, Category.assoc]

private theorem evalRun (r : T ⟶ cylinderMappingFiber x y)
    (i : Δ[0] ⟶ T) (e : Q.Edge x y) (h : i ≫ r = vertex e) :
    atVertex i (run r) = SSet.yonedaEquiv.symm e.edge := by
  apply (atVertex_eq _ _ _).mpr
  rw [← run_naturality, h, run_vertex]

end Faces

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}

local notation "V" => SimplicialCategory.homEquiv'

variable {f : of X ⟶ of Y} {g : of Y ⟶ of X}
  {η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g))}
  {ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))}
  {α : RightFiller f g η ε} {m : UnitChoice f g η} {n : CounitChoice f g ε}

local notation "a₁" => rightFirst f g η
local notation "a₂" => rightSecond f g ε
local notation "G" => eHomWhiskerLeft SSet Y (g : Y ⟶ X)
local notation "I" => vertex (Edge.id (V Y X g))
local notation "U" => L g
local notation "ℓ" => run (𝟙 U)

private theorem postCounit (T : SSet.{v}) :
    fixed T ε ≫ G = fixed T a₂ := by
  rw [fixed, fixed, Category.assoc, SSet.yonedaEquiv_symm_comp]
  exact congrArg (fun t ↦ fst _ _ ≫ SSet.yonedaEquiv.symm t) (post_edge ε g)

private theorem preUnit (T : SSet.{v}) :
    fixed T η ≫ eHomWhiskerRight (C := C) SSet (g : Y ⟶ X) X = fixed T a₁ := by
  rw [fixed, fixed, Category.assoc, SSet.yonedaEquiv_symm_comp]
  exact congrArg (fun t ↦ fst _ _ ≫ SSet.yonedaEquiv.symm t) (pre_edge g η)

private def unitPart (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
    (i j : Fin 2) : Δ[2] ⊗ U ⟶ sHom Y X :=
  lift (stdSimplex.σ i ▷ U ≫ ℓ) (stdSimplex.σ j ▷ U ≫ fixed U η) ≫ sHomComp Y X X

private theorem unitEdges :
    stdSimplex.δ 2 ▷ U ≫ unitPart η 0 1 = fixed U a₁ ∧
    stdSimplex.δ 0 ▷ U ≫ unitPart η 0 1 =
      ℓ ≫ eHomWhiskerLeft SSet Y (f : X ⟶ Y) ≫ G ∧
    stdSimplex.δ 2 ▷ U ≫ unitPart η 1 0 = ℓ ∧
    stdSimplex.δ 0 ▷ U ≫ unitPart η 1 0 = fixed U a₁ ∧
    stdSimplex.δ 1 ▷ U ≫ unitPart η 0 1 = stdSimplex.δ 1 ▷ U ≫ unitPart η 1 0 := by
  have h := (cylinderMappingFiberHomEquiv _ _ (𝟙 U)).property
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [unitPart, CartesianMonoidalCategory.comp_lift_assoc, repeat_src _ h.1, repeat₂]
    exact (precomp g _).trans (preUnit U)
  · rw [unitPart, CartesianMonoidalCategory.comp_lift_assoc, repeat₀,
      repeat_tgt _ (fixed_end _ _)]
    refine (post ℓ (f ≫ g)).trans ?_
    exact congrArg (ℓ ≫ ·) (eHomWhiskerLeft_comp SSet Y (f : X ⟶ Y) (g : Y ⟶ X))
  · rw [unitPart, CartesianMonoidalCategory.comp_lift_assoc, repeat₂,
      repeat_src _ (fixed_start _ _), post]
    erw [eHomWhiskerLeft_id, Category.comp_id]
  · rw [unitPart, CartesianMonoidalCategory.comp_lift_assoc, repeat_tgt _ h.2, repeat₀]
    exact (precomp g _).trans (preUnit U)
  · rw [unitPart, unitPart, CartesianMonoidalCategory.comp_lift_assoc,
      CartesianMonoidalCategory.comp_lift_assoc, repeat₁, repeat₁, repeat₁, repeat₁]

private theorem unitId (i j : Fin 2) :
    atVertex I (unitPart η i j) = stdSimplex.σ j ≫ SSet.yonedaEquiv.symm (a₁).edge := by
  apply (atVertex_eq _ _ _).mpr
  rw [unitPart, CartesianMonoidalCategory.comp_lift_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc, ← run_naturality, Category.comp_id, run_vertex, fixed_id,
    SSet.comp_const]
  rw [fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  refine (precomp g _).trans ?_
  rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc,
    Category.assoc, SSet.yonedaEquiv_symm_comp]
  exact congrArg (fun t ↦ fst _ _ ≫ stdSimplex.σ j ≫ SSet.yonedaEquiv.symm t) (pre_edge g η)

variable (r : Prism (Δ[2] ◁ vertex (Edge.id (V Y X g)) ≫ n.triangle)
    (vertex (Edge.id (V Y X g)) ≫ n.map) (Edge.CompStruct.idComp ε))

/-- At the identity use the unit prism of ψ. At its far end the tetrahedron
is the middle degeneracy of the chosen composite for φ at ε. -/
private theorem prefixFill [Quasicategory (sHom Y X)] (m : UnitChoice f g η) :
    ∃ D : Δ[3] ⊗ Δ[1] ⟶ sHom Y X,
      stdSimplex.δ 0 ▷ _ ≫ D = r.diagram ≫ G ∧
      stdSimplex.δ 2 ▷ _ ≫ D = Δ[2] ◁ r.path ≫ m.triangle ∧
      stdSimplex.δ 3 ▷ _ ≫ D = stdSimplex.σ 1 ▷ _ ≫ fixed Δ[1] a₁ ∧
      atVertex (stdSimplex.δ 0) D = stdSimplex.σ 1 ≫ atVertex (vertex ε) m.triangle := by
  apply fillAt
  · rw [← Category.assoc, r.first, fixed_id, SSet.const_comp,
      repeat_tgt _ (fixed_end _ _)]
    have h : (G).app _ (V Y Y (g ≫ f)) = V Y X ((g ≫ f) ≫ g) :=
      congrArg (HomotopyCategory.objEquiv (X := sHom Y X))
        (CatEnrichedOrdinary.homEquiv_comp (g ≫ f) g).symm
    exact congrArg SSet.const h
  · rw [← Category.assoc, r.diagonal, ← whisker_exchange_assoc, m.second,
      ← Category.assoc (Δ[1] ◁ r.path), ← run_naturality, Category.comp_id]
  · simp only [← whisker_exchange_assoc, m.first, repeat₂, fixed,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · have h := stdSimplex.{v}.δ_comp_σ_of_le (n := 1) (i := 0) (j := 0) (by decide)
    rw [show (0 : Fin 3).castSucc = 0 by decide, show (0 : Fin 2).succ = 1 by decide] at h
    rw [← Category.assoc, h, Category.assoc, atVertex_pre, m.second]
    symm
    apply (atVertex_eq _ _ _).mpr
    rw [← Category.assoc, r.top, Category.assoc, Edge.CompStruct.idComp_simplex,
      ← stdSimplex.σ_comp_yonedaEquiv_symm, Category.assoc]
    have evt : atVertex (vertex ε) (run (𝟙 (K f g)) ≫ G) =
        SSet.yonedaEquiv.symm ε.edge ≫ G := by
      rw [atVertex, ← Category.assoc, ← atVertex, evalRun _ _ ε (Category.comp_id _)]
    rw [evt]
  · rw [← Category.assoc, dsimp% stdSimplex.δ_comp_σ_succ (i := (1 : Fin 3)),
      Category.id_comp, evalNat, r.finish]
  · have h := stdSimplex.{v}.δ_comp_σ_of_gt (n := 1) (i := 2) (j := 1) (by decide)
    rw [show (2 : Fin 3).succ = 3 by decide, show (1 : Fin 2).castSucc = 1 by decide] at h
    rw [← Category.assoc, h, Category.assoc, atVertex_pre, m.first,
      ← atVertex_pre, fixed, fixed, evalConst, evalConst]

private theorem leftFill [Quasicategory (sHom Y X)] (m : UnitChoice f g η)
    (D : Δ[3] ⊗ Δ[1] ⟶ sHom Y X)
    (d₀ : stdSimplex.δ 0 ▷ _ ≫ D = r.diagram ≫ G)
    (d₂ : stdSimplex.δ 2 ▷ _ ≫ D = Δ[2] ◁ r.path ≫ m.triangle)
    (d₃ : stdSimplex.δ 3 ▷ _ ≫ D = stdSimplex.σ 1 ▷ _ ≫ fixed Δ[1] a₁) :
    ∃ W : Δ[3] ⊗ U ⟶ sHom Y X,
      stdSimplex.δ 0 ▷ _ ≫ W = n.triangle ≫ G ∧
      stdSimplex.δ 2 ▷ _ ≫ W = Δ[2] ◁ n.map ≫ m.triangle ∧
      stdSimplex.δ 3 ▷ _ ≫ W = unitPart η 0 1 ∧
      atVertex I W = atVertex (stdSimplex.δ 1) D := by
  obtain ⟨s, t, _⟩ := unitEdges (η := η)
  apply fillAt
  · rw [← Category.assoc, n.first, Category.assoc, t]
  · rw [← Category.assoc, n.diagonal, ← whisker_exchange_assoc, m.second,
      ← Category.assoc (Δ[1] ◁ n.map), ← run_naturality, Category.comp_id]
  · simp only [← whisker_exchange_assoc, m.first, s, fixed,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · rw [atVertex_pre, d₀]
    apply (atVertex_eq _ _ _).mpr
    rw [← Category.assoc, r.bottom, Category.assoc, evalSide]
  · rw [atVertex_pre, d₂, evalNat, evalNat, r.start]
  · rw [atVertex_pre, d₃, ← atVertex_pre, fixed, evalConst, unitId]

private theorem rightFill [Quasicategory (sHom Y X)] (α : RightFiller f g η ε) :
    ∃ W : Δ[3] ⊗ U ⟶ sHom Y X,
      stdSimplex.δ 0 ▷ _ ≫ W = fst _ _ ≫ SSet.yonedaEquiv.symm α.simplex ∧
      stdSimplex.δ 2 ▷ _ ≫ W = stdSimplex.σ 1 ▷ U ≫ ℓ ∧
      stdSimplex.δ 3 ▷ _ ≫ W = unitPart η 1 0 ∧
      atVertex I W = stdSimplex.σ 0 ≫ SSet.yonedaEquiv.symm α.simplex := by
  obtain ⟨_, _, s, t, _⟩ := unitEdges (η := η)
  have h := (cylinderMappingFiberHomEquiv _ _ (𝟙 U)).property
  apply fillAt
  · rw [t, CartesianMonoidalCategory.whiskerRight_fst_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      α.d₂]
  · rw [repeat_tgt _ h.2, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, α.d₁]
    exact fixed_id _ _
  · rw [s, repeat₂]
  · rw [← Category.assoc, dsimp% stdSimplex.δ_comp_σ_self (i := (0 : Fin 3)),
      Category.id_comp, evalConst]
  · have j := stdSimplex.{v}.δ_comp_σ_of_gt (n := 1) (i := 1) (j := 0) (by decide)
    rw [show (1 : Fin 3).succ = 2 by decide, show (0 : Fin 2).castSucc = 0 by decide] at j
    rw [← Category.assoc, j, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, α.d₁,
      ← atVertex_pre, evalRun _ _ (Edge.id (V Y X g)) (Category.comp_id _),
      Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const, SSet.comp_const, SSet.comp_const]
  · have j := stdSimplex.{v}.δ_comp_σ_of_gt (n := 1) (i := 2) (j := 0) (by decide)
    rw [show (2 : Fin 3).succ = 3 by decide, show (0 : Fin 2).castSucc = 0 by decide] at j
    rw [← Category.assoc, j, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, α.d₂, unitId]

variable (p : Prism (Δ[2] ◁ vertex ε ≫ m.triangle) (vertex ε ≫ m.map) α)

private theorem identityTriangle [Quasicategory (sHom Y X)]
    (D : Δ[3] ⊗ Δ[1] ⟶ sHom Y X)
    (d₀ : stdSimplex.δ 0 ▷ _ ≫ D = r.diagram ≫ G)
    (d₂ : stdSimplex.δ 2 ▷ _ ≫ D = Δ[2] ◁ r.path ≫ m.triangle)
    (d₃ : stdSimplex.δ 3 ▷ _ ≫ D = stdSimplex.σ 1 ▷ _ ≫ fixed Δ[1] a₁)
    (dt : atVertex (stdSimplex.δ 0) D = stdSimplex.σ 1 ≫ atVertex (vertex ε) m.triangle) :
    ∃ (J : Δ[2] ⊗ Δ[1] ⟶ sHom Y X) (t : Δ[2] ⟶ U),
      Δ[2] ◁ stdSimplex.δ 1 ≫ J = Δ[2] ◁ stdSimplex.δ 1 ≫ stdSimplex.δ 1 ▷ _ ≫ D ∧
      Δ[2] ◁ stdSimplex.δ 0 ≫ J = fst _ _ ≫ SSet.yonedaEquiv.symm α.simplex ∧
      stdSimplex.δ 2 ▷ _ ≫ J = fixed _ a₁ ∧ stdSimplex.δ 0 ▷ _ ≫ J = fixed _ a₂ ∧
      stdSimplex.δ 1 ▷ _ ≫ J = run (stdSimplex.δ 1 ≫ t) ∧
      stdSimplex.δ 2 ≫ t = r.path ≫ m.map ∧ stdSimplex.δ 0 ≫ t = p.path := by
  let F := stdSimplex.δ 1 ▷ Δ[1] ≫ D
  obtain ⟨h₂, h₀, h₁⟩ := missing D
  have f₂ : stdSimplex.δ 2 ▷ _ ≫ F = fixed _ a₁ := by
    unfold F
    rw [h₂, d₃, repeat₁]
  have f₀ : stdSimplex.δ 0 ▷ _ ≫ F = fixed _ a₂ := by
    unfold F
    rw [h₀, d₀, ← Category.assoc, r.second, postCounit]
  have fl : stdSimplex.δ 1 ▷ _ ≫ F = run (r.path ≫ m.map) := by
    unfold F
    rw [h₁, d₂, ← whisker_exchange_assoc, m.diagonal, run_naturality]
  have glue : Δ[2] ◁ stdSimplex.δ 0 ≫ F = Δ[2] ◁ stdSimplex.δ 1 ≫ p.diagram := by
    have h : atVertex (stdSimplex.δ 0) F = atVertex (vertex ε) m.triangle := by
      unfold F
      rw [← atVertex_pre, dt, ← Category.assoc,
        dsimp% stdSimplex.δ_comp_σ_self (i := (1 : Fin 3)), Category.id_comp]
    rw [p.bottom, ← evalSide, h, evalSide]
  rw [← p.top]
  exact composePrisms _ _ F p.diagram _ _ f₂ f₀ p.first p.second fl p.diagonal glue

private theorem unitEnd :
    leftCylinderEndpoint 0 U ≫ stdSimplex.δ 1 ▷ U ≫ unitPart η 1 0 = SSet.const (V Y X g) := by
  have h := (cylinderMappingFiberHomEquiv _ _ (𝟙 U)).property
  rw [unitPart, CartesianMonoidalCategory.comp_lift_assoc, repeat₁, repeat₁,
    CartesianMonoidalCategory.comp_lift_assoc, run, h.1, fixed_start, post]
  erw [eHomWhiskerLeft_id, Category.comp_id]

open TransposePathTransport

/-- On the entire L, deform φψ to the identity. At the identity the
homotopy is the diagonal of a triangle whose edges are the image of the
given right-unit path under φ and the given α path, in traversal order. -/
theorem prescribed_homotopy [Quasicategory (sHom Y X)] :
    ∃ (ρ : SSet.Homotopy (n.map ≫ m.map) (𝟙 U)) (t : Δ[2] ⟶ U),
      stdSimplex.δ 2 ≫ t = r.path ≫ m.map ∧ stdSimplex.δ 0 ≫ t = p.path ∧
      point (stdSimplex.δ 1 ≫ t) = I ≫ family ρ := by
  obtain ⟨D, d₀, d₂, d₃, dt⟩ := prefixFill r m
  obtain ⟨W, w₀, w₂, w₃, wi⟩ := leftFill r m D d₀ d₂ d₃
  obtain ⟨Z, z₀, z₂, z₃, zi⟩ := rightFill α
  obtain ⟨J, t, js, jt, j₂, j₀, jl, hl, hr⟩ := identityTriangle r p D d₀ d₂ d₃ dt
  obtain ⟨s, u, v⟩ := missing W
  obtain ⟨s', u', v'⟩ := missing Z
  have l : stdSimplex.δ 0 ▷ _ ≫ stdSimplex.δ 1 ▷ _ ≫ Z = fixed _ a₂ := by
    rw [u', z₀, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, α.d₀]
    rfl
  have h : Δ[2] ◁ I ≫ stdSimplex.δ 1 ▷ _ ≫ Z =
      fst _ _ ≫ SSet.yonedaEquiv.symm α.simplex := by
    rw [← evalSide, ← atVertex_pre, zi, ← Category.assoc (stdSimplex.δ 1) (stdSimplex.σ 0),
      dsimp% stdSimplex.δ_comp_σ_succ (i := (0 : Fin 3)), Category.id_comp]
  have spine : curry J ≫ restrictSpine (sHom Y X) =
      stdSimplex.isTerminalObj₀.from _ ≫ I ≫
        curry (stdSimplex.δ 1 ▷ _ ≫ Z) ≫ restrictSpine (sHom Y X) := by
    rw [← Category.assoc _ I]
    apply spine_pre
    · rw [j₂, MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc,
        h, CartesianMonoidalCategory.whiskerRight_fst_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        α.d₂, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [j₀, l, fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  have left : Δ[2] ◁ stdSimplex.δ 1 ≫ J = Δ[2] ◁ I ≫ stdSimplex.δ 1 ▷ _ ≫ W := by
    rw [js, ← evalSide, ← evalSide I, ← atVertex_pre, ← atVertex_pre, wi]
  obtain ⟨ρ, e⟩ := compareAt I (stdSimplex.δ 1 ▷ _ ≫ W) (stdSimplex.δ 1 ▷ _ ≫ Z)
    (n.map ≫ m.map) (𝟙 U)
    (by rw [s, s', w₃, z₃, (unitEdges (η := η)).2.2.2.2])
    (by rw [l, u, w₀, ← Category.assoc, n.second, postCounit])
    (by rw [v, w₂, ← whisker_exchange_assoc, m.diagonal, run_naturality])
    (by rw [v', z₂, repeat₁])
    (by rw [s', z₃, unitEnd]) (by rw [l, fixed_end])
    J _ left (jt.trans h.symm) spine jl
  exact ⟨ρ, t, hl, hr, e⟩

/-- For the original triangles the actual transpose maps are homotopy
inverses. Any choices of the two composing families work. -/
theorem transpose_inverse [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]
    (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
    (m : UnitChoice f g η) (n : CounitChoice f g ε) :
    HasSimplicialHomotopyInverse m.map ∧ HasSimplicialHomotopyInverse n.map := by
  obtain ⟨p⟩ := alpha_prism f g η ε m α
  obtain ⟨r⟩ := unit_prism f g ε n
  obtain ⟨ρ, _⟩ := prescribed_homotopy r p
  have σ := counit_homotopy f g η ε β m n
  exact ⟨⟨n.map, σ, ⟨ρ⟩⟩, ⟨m.map, ⟨ρ⟩, σ⟩⟩

/-- The fixed-pair comparison at the counit, with both homotopies
constructed. Keep the tetrahedron extending τ, the value of ρ at the
identity, both ordered composites and both evaluations on full path spaces.
The varying-target identification and higher prism comparison remain open. -/
theorem transport_with_triangles [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]
    (β : LeftFiller f g η ε) :
    ∃ (D : CounitPasting f g η ε β m n) (ρ : SSet.Homotopy (n.map ≫ m.map) (𝟙 U))
      (a : Δ[2] ⟶ U) (b : Δ[2] ⟶ K f g) (z w : Δ[0] ⟶ overUnit m.map n.map r.path),
      (horn 3 2).ι ≫ atVertex (vertex ε) D.right = (tau f g η ε β).diagram ∧
      stdSimplex.δ 2 ≫ a = r.path ≫ m.map ∧ stdSimplex.δ 0 ≫ a = p.path ∧
      point (stdSimplex.δ 1 ≫ a) = I ≫ family ρ ∧
      stdSimplex.δ 2 ≫ b = p.path ≫ n.map ∧ stdSimplex.δ 0 ≫ b = r.path ∧
      value m.map n.map r.path z 1 = I ≫ n.map ≫ family D.trace.homotopy ∧
      value m.map n.map r.path w 1 = I ≫ family ρ ≫ (ihom Δ[1]).map n.map ∧
      value m.map n.map r.path z 0 = vertex ε ≫ family D.trace.homotopy ∧
      value m.map n.map r.path w 0 = point (stdSimplex.δ 1 ≫ b) ∧
      ∀ i : Fin 2, HasSimplicialHomotopyInverse
        (cylinderMappingFiberMap (edgeSectionEvaluation (arrowEndpoints (K f g))
          (endpoints m.map n.map r.path) i) (SSet.yonedaEquiv z) (SSet.yonedaEquiv w)) := by
  obtain ⟨D⟩ := counit_pasting f g η ε β m n
  obtain ⟨ρ, a, ha₂, ha₀, ha₁⟩ := prescribed_homotopy r p
  obtain ⟨b, z, w, h⟩ := at_counit p r D.trace.homotopy ρ a ha₂ ha₀ ha₁
  exact ⟨D, ρ, a, b, z, w, at_counit_tau _ _ _ _ _ _ _ D, ha₂, ha₀, ha₁, h⟩

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose
