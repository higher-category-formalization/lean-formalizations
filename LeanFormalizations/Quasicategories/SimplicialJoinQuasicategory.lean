module

public import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
public import LeanFormalizations.Quasicategories.SimplicialJoinUnit
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Joins of quasicategories

HTT Proposition 1.2.8.3 (Joyal, IAS April 9, 2017, printed p. 41).
We use the interval projection to read the ordered cut of a simplex.
An inner horn over a mixed cut contains both full blocks. Over a constant
cut, the horn belongs to a single factor.

Compare TauCeti's `SSet.join.quasicategory` (The Tau Ceti contributors,
`TauCeti/AlgebraicTopology/SimplicialSet/Join/Basic.lean`, fbeda6c2032b)
and SerrePositivity's `join_quasicategory` (`CovariantTransport/JoinQuasicategory.lean`,
d5ba1dd6c7b8). These Apache-2.0 developments use other join presentations.
Here the comparison with endpoint data is proved for the Kan extension
itself via its cut decomposition and its representable isomorphism.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct

universe u

namespace LeanFormalizations.Quasicategories

open SSet AugmentedSimplexCategory

noncomputable section

variable {X Y T : SSet.{u}} {n p q : ℕ}

private def point (X : SSet.{u}) : X ⟶ Δ[0] :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

private def color (X Y : SSet.{u}) : simplicialJoin X Y ⟶ Δ[1] :=
  simplicialJoinBifunctor.map (point X ×ₘ point Y) ≫ (simplicialJoinStdIso 0 0).hom

private abbrev endpoint (T : SSet.{u}) (i : Fin 2) : T ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

private theorem inl_color (X Y : SSet.{u}) :
    simplicialJoinInl X Y ≫ color X Y = endpoint X 0 := by
  rw [color, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    simplicialJoinStdIso_inl]
  change point X ≫ stdSimplex.δ (1 : Fin 2) = _
  rw [stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem inr_color (X Y : SSet.{u}) :
    simplicialJoinInr X Y ≫ color X Y = endpoint Y 1 := by
  rw [color, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    simplicialJoinStdIso_inr]
  change point Y ≫ stdSimplex.δ (0 : Fin 2) = _
  rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem mono_inl (X Y : SSet.{u}) : Mono (simplicialJoinInl X Y) := by
  let i := initial.to Y
  let : Mono i := inferInstanceAs (Mono (initial.to Y))
  have : IsIso (simplicialJoinInl X (⊥_ SSet.{u})) := isIso_simplicialJoinInl_initial X
  have : Mono (simplicialJoinBifunctor.map (𝟙 X ×ₘ i)) := simplicialJoin_map_mono (𝟙 X) i
  have h := simplicialJoinInl_naturality (𝟙 X) i
  rw [Category.id_comp] at h
  rw [← h]
  infer_instance

private theorem mono_inr (X Y : SSet.{u}) : Mono (simplicialJoinInr X Y) := by
  let i := initial.to X
  let : Mono i := inferInstanceAs (Mono (initial.to X))
  have : IsIso (simplicialJoinInr (⊥_ SSet.{u}) Y) := isIso_simplicialJoinInr_initial Y
  have : Mono (simplicialJoinBifunctor.map (i ×ₘ 𝟙 Y)) := simplicialJoin_map_mono i (𝟙 Y)
  have h := simplicialJoinInr_naturality i (𝟙 Y)
  rw [Category.id_comp] at h
  rw [← h]
  infer_instance

-- This is the joined simplex also used in TwistedArrowZeroSection.
private def splice (x : Δ[p] ⟶ X) (y : Δ[q] ⟶ Y) : Δ[p + q + 1] ⟶ simplicialJoin X Y :=
  (simplicialJoinStdIso p q).inv ≫ simplicialJoinBifunctor.map (x ×ₘ y)

private theorem splice_left (x : Δ[p] ⟶ X) (y : Δ[q] ⟶ Y) :
    stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ splice x y = x ≫ simplicialJoinInl X Y := by
  rw [splice, ← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc,
    simplicialJoinInl_naturality]

private theorem splice_right (x : Δ[p] ⟶ X) (y : Δ[q] ⟶ Y) :
    stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ splice x y = y ≫ simplicialJoinInr X Y := by
  rw [splice, ← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
    simplicialJoinInr_naturality]

local notation "unitAt(" X "," Y ")" =>
  (augmentedOrdinalSum.lanUnit.app (terminalAugmentation.obj X ⊠ terminalAugmentation.obj Y))
local notation "pairAt(" p "," q ")" =>
  ((op (WithInitial.of ⦋p⦌), op (WithInitial.of ⦋q⦌)) :
    AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ)

private theorem representable_generator (p q : ℕ) :
    SSet.yonedaEquiv (simplicialJoinStdIso.{u} p q).inv =
      unitAt((Δ[p] : SSet.{u}), Δ[q]).app pairAt(p, q)
        (SSet.yonedaEquiv (𝟙 Δ[p]), SSet.yonedaEquiv (𝟙 Δ[q])) := by
  let e := simplicialJoinStdIso.{u} p q
  apply (mono_iff_injective (e.hom.app (op ⦋p + q + 1⦌))).mp inferInstance
  rw [← SSet.yonedaEquiv_comp, Iso.inv_hom_id]
  have h := NatTrans.congr_app (augmentedJoinStdIso_fac.{u} ⦋p⦌ ⦋q⦌) pairAt(p, q)
  refine (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h
    (SSet.yonedaEquiv (𝟙 Δ[p]), SSet.yonedaEquiv (𝟙 Δ[q]))).trans ?_ |>.symm
  change ULift.up (𝟙 (WithInitial.of ⦋p⦌ : AugmentedSimplexCategory) ⊗ₘ
    𝟙 (WithInitial.of ⦋q⦌ : AugmentedSimplexCategory)) = _
  rw [tensor_id]
  rfl

private theorem splice_generator (x : Δ[p] ⟶ X) (y : Δ[q] ⟶ Y) :
    SSet.yonedaEquiv (splice x y) =
      unitAt(X, Y).app pairAt(p, q) (SSet.yonedaEquiv x, SSet.yonedaEquiv y) := by
  rw [splice, SSet.yonedaEquiv_comp, representable_generator]
  let f := (externalProductBifunctor _ _ _).map
    (terminalAugmentation.map x ×ₘ terminalAugmentation.map y)
  have h := NatTrans.congr_app (augmentedOrdinalSum.lanUnit.naturality f) pairAt(p, q)
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h.symm
    (SSet.yonedaEquiv (𝟙 Δ[p]), SSet.yonedaEquiv (𝟙 Δ[q]))

-- The two simplices can be eliminated together when they have the same cut.
private theorem sameCut_induction
    (P : ∀ k, (Δ[k] ⟶ simplicialJoin X Y) → (Δ[k] ⟶ simplicialJoin X Y) → Prop)
    (left : ∀ k (x x' : Δ[k] ⟶ X),
      P k (x ≫ simplicialJoinInl X Y) (x' ≫ simplicialJoinInl X Y))
    (right : ∀ k (y y' : Δ[k] ⟶ Y),
      P k (y ≫ simplicialJoinInr X Y) (y' ≫ simplicialJoinInr X Y))
    (both : ∀ k l (x x' : Δ[k] ⟶ X) (y y' : Δ[l] ⟶ Y), P _ (splice x y) (splice x' y'))
    (c : Fin (n + 2)) (s t : simplicialJoinCutTerms X Y (op ⦋n⦌) c) :
    P n (SSet.yonedaEquiv.symm (simplicialJoinDegreeEquiv X Y (op ⦋n⦌) ⟨c, s⟩))
      (SSet.yonedaEquiv.symm (simplicialJoinDegreeEquiv X Y (op ⦋n⦌) ⟨c, t⟩)) := by
  rw [simplicialJoinDegreeEquiv_mk, simplicialJoinDegreeEquiv_mk]
  revert s t
  unfold simplicialJoinCutTerms
  obtain ⟨A, B, e, hj⟩ := joinCutObject_eq_mk (.of ⦋n⦌) c
  rw [hj]
  clear hj c
  rcases A with ⟨⟨p⟩⟩ | _ <;> rcases B with ⟨⟨q⟩⟩ | _
  · cases e
    change ∀ s t : X _⦋p⦌ × Y _⦋q⦌, _
    rintro ⟨x, y⟩ ⟨x', y'⟩
    let f := unitAt(X, Y).app pairAt(p, q)
    let J := augmentedJoinBifunctor.obj (terminalAugmentation.obj X, terminalAugmentation.obj Y)
    change P _ (SSet.yonedaEquiv.symm ((f ≫ J.map (𝟙 _)) (x, y)))
      (SSet.yonedaEquiv.symm ((f ≫ J.map (𝟙 _)) (x', y')))
    erw [J.map_id, Category.comp_id]
    obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.surjective x
    obtain ⟨b, rfl⟩ := SSet.yonedaEquiv.surjective y
    obtain ⟨a', rfl⟩ := SSet.yonedaEquiv.surjective x'
    obtain ⟨b', rfl⟩ := SSet.yonedaEquiv.surjective y'
    have hb := both p q a a' b b'
    rw [← SSet.yonedaEquiv.symm_apply_apply (splice a b),
      ← SSet.yonedaEquiv.symm_apply_apply (splice a' b'),
      splice_generator, splice_generator] at hb
    exact hb
  · cases e
    change ∀ s t : X _⦋n⦌ × PUnit, _
    rintro ⟨x, y⟩ ⟨x', y'⟩
    let f := unitAt(X, Y).app (op (.of ⦋n⦌), op .star)
    let J := augmentedJoinBifunctor.obj (terminalAugmentation.obj X, terminalAugmentation.obj Y)
    change P _ (SSet.yonedaEquiv.symm ((f ≫ J.map (𝟙 _)) (x, y)))
      (SSet.yonedaEquiv.symm ((f ≫ J.map (𝟙 _)) (x', y')))
    erw [J.map_id, Category.comp_id]
    cases y
    cases y'
    have h := left n (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm x')
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at h
    exact h
  · cases e
    change ∀ s t : PUnit × Y _⦋n⦌, _
    rintro ⟨x, y⟩ ⟨x', y'⟩
    let f := unitAt(X, Y).app (op .star, op (.of ⦋n⦌))
    let J := augmentedJoinBifunctor.obj (terminalAugmentation.obj X, terminalAugmentation.obj Y)
    change P _ (SSet.yonedaEquiv.symm ((f ≫ J.map (𝟙 _)) (x, y)))
      (SSet.yonedaEquiv.symm ((f ≫ J.map (𝟙 _)) (x', y')))
    erw [J.map_id, Category.comp_id]
    cases x
    cases x'
    have h := right n (SSet.yonedaEquiv.symm y) (SSet.yonedaEquiv.symm y')
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at h
    exact h
  · cases e


private theorem sameColor_induction
    (P : ∀ k, (Δ[k] ⟶ simplicialJoin X Y) → (Δ[k] ⟶ simplicialJoin X Y) → Prop)
    (left : ∀ k (x x' : Δ[k] ⟶ X),
      P k (x ≫ simplicialJoinInl X Y) (x' ≫ simplicialJoinInl X Y))
    (right : ∀ k (y y' : Δ[k] ⟶ Y),
      P k (y ≫ simplicialJoinInr X Y) (y' ≫ simplicialJoinInr X Y))
    (both : ∀ k l (x x' : Δ[k] ⟶ X) (y y' : Δ[l] ⟶ Y), P _ (splice x y) (splice x' y'))
    (σ τ : Δ[n] ⟶ simplicialJoin X Y) (h : σ ≫ color X Y = τ ≫ color X Y) :
    P n σ τ := by
  let f := simplicialJoinBifunctor.map (point X ×ₘ point Y)
  have he : σ ≫ f = τ ≫ f := by
    apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
    rw [Category.assoc, Category.assoc]
    exact h
  have hc := congrArg SSet.yonedaEquiv he
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at hc
  obtain ⟨⟨c, s⟩, hs⟩ := (simplicialJoinDegreeEquiv X Y _).surjective (SSet.yonedaEquiv σ)
  obtain ⟨⟨d, t⟩, ht⟩ := (simplicialJoinDegreeEquiv X Y _).surjective (SSet.yonedaEquiv τ)
  unfold f at hc
  rw [← hs, ← ht, simplicialJoinDegreeEquiv_map, simplicialJoinDegreeEquiv_map] at hc
  have hcd : c = d :=
    congrArg Sigma.fst ((simplicialJoinDegreeEquiv _ _ _).injective hc)
  subst d
  have hp := sameCut_induction P left right both c s t
  rw [hs, ht, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hp
  exact hp

private theorem pre_endpoint (f : T ⟶ X) (i : Fin 2) :
    f ≫ endpoint X i = endpoint T i := SSet.comp_const _ _

private theorem endpoints_ne (n : ℕ) :
    endpoint (Δ[n] : SSet.{u}) 0 ≠ endpoint Δ[n] 1 := by
  intro h
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have he := congrArg (fun f ↦ v ≫ f) h
  rw [pre_endpoint, pre_endpoint] at he
  have ht := congrArg SSet.yonedaEquiv he
  unfold endpoint at ht
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at ht
  exact Fin.zero_ne_one (stdSimplex.obj₀Equiv.symm.injective ht)

private theorem factor_of_simplices {U V : SSet.{u}} (f : T ⟶ V) (j : U ⟶ V) [Mono j]
    (h : ∀ k (a : Δ[k] ⟶ T), ∃ b, a ≫ f = b ≫ j) : ∃ b, f = b ≫ j := by
  have hf : Subcomplex.range f ≤ Subcomplex.range j := by
    rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.surjective x
    obtain ⟨b, hb⟩ := h k a
    refine ⟨SSet.yonedaEquiv b, ?_⟩
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hb]
  refine ⟨Subcomplex.lift f hf ≫ inv (Subcomplex.toRange j), ?_⟩
  have hi : inv (Subcomplex.toRange j) ≫ j = (Subcomplex.range j).ι := by
    rw [IsIso.inv_comp_eq]
    rfl
  rw [Category.assoc, hi, Subcomplex.lift_ι]

-- Over either endpoint the entire map factors through that input.
private theorem pure_simplex (σ : Δ[n] ⟶ simplicialJoin X Y) :
    (σ ≫ color X Y = endpoint Δ[n] 0 → ∃ x, σ = x ≫ simplicialJoinInl X Y) ∧
    (σ ≫ color X Y = endpoint Δ[n] 1 → ∃ y, σ = y ≫ simplicialJoinInr X Y) := by
  refine sameColor_induction (fun k f _ ↦
    (f ≫ color X Y = endpoint Δ[k] 0 → ∃ x, f = x ≫ simplicialJoinInl X Y) ∧
    (f ≫ color X Y = endpoint Δ[k] 1 → ∃ y, f = y ≫ simplicialJoinInr X Y)) ?_ ?_ ?_ σ σ rfl
  · intro k x _
    rw [Category.assoc, inl_color, pre_endpoint]
    exact ⟨fun _ ↦ ⟨x, rfl⟩, fun he ↦ (endpoints_ne k he).elim⟩
  · intro k y _
    rw [Category.assoc, inr_color, pre_endpoint]
    exact ⟨fun he ↦ (endpoints_ne k he.symm).elim, fun _ ↦ ⟨y, rfl⟩⟩
  · intro k l x _ y _
    constructor
    · intro he
      have h := congrArg (fun f ↦ stdSimplex.map (inr' ⦋k⦌ ⦋l⦌) ≫ f) he
      rw [← Category.assoc, splice_right, Category.assoc, inr_color,
        pre_endpoint, pre_endpoint] at h
      exact (endpoints_ne l h.symm).elim
    · intro he
      have h := congrArg (fun f ↦ stdSimplex.map (inl' ⦋k⦌ ⦋l⦌) ≫ f) he
      rw [← Category.assoc, splice_left, Category.assoc, inl_color,
        pre_endpoint, pre_endpoint] at h
      exact (endpoints_ne k h).elim

private theorem pure_left (f : T ⟶ simplicialJoin X Y) (h : f ≫ color X Y = endpoint T 0) :
    ∃ x, f = x ≫ simplicialJoinInl X Y := by
  have := mono_inl X Y
  apply factor_of_simplices
  intro k a
  exact (pure_simplex (a ≫ f)).1 (by rw [Category.assoc, h, pre_endpoint])

private theorem pure_right (f : T ⟶ simplicialJoin X Y) (h : f ≫ color X Y = endpoint T 1) :
    ∃ y, f = y ≫ simplicialJoinInr X Y := by
  have := mono_inr X Y
  apply factor_of_simplices
  intro k a
  exact (pure_simplex (a ≫ f)).2 (by rw [Category.assoc, h, pre_endpoint])

/-- The interval coordinate of a simplicial join, obtained by collapsing both factors to
`Δ[0]`. -/
def simplicialJoinColor (X Y : SSet.{u}) : simplicialJoin X Y ⟶ Δ[1] :=
  color X Y

theorem simplicialJoinColor_eq (X Y : SSet.{u}) :
    simplicialJoinColor X Y =
      simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from X ×ₘ
        stdSimplex.isTerminalObj₀.from Y) ≫ (simplicialJoinStdIso 0 0).hom := by
  have hx : point X = stdSimplex.isTerminalObj₀.from X := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hy : point Y = stdSimplex.isTerminalObj₀.from Y := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [simplicialJoinColor, color, hx, hy]

@[reassoc]
theorem simplicialJoinColor_naturality {X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialJoinBifunctor.map (f ×ₘ g) ≫ simplicialJoinColor X' Y' =
      simplicialJoinColor X Y := by
  have hx : f ≫ point X' = point X := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hy : g ≫ point Y' = point Y := stdSimplex.isTerminalObj₀.hom_ext _ _
  have h : (f ×ₘ g) ≫ (point X' ×ₘ point Y') = (point X ×ₘ point Y) := Prod.ext hx hy
  rw [simplicialJoinColor, simplicialJoinColor, color, color, ← Category.assoc, ← Functor.map_comp, h]

@[reassoc]
theorem simplicialJoinInl_color (X Y : SSet.{u}) :
    simplicialJoinInl X Y ≫ simplicialJoinColor X Y =
      stdSimplex.isTerminalObj₀.from X ≫ stdSimplex.δ (1 : Fin 2) := by
  rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
  exact inl_color X Y

@[reassoc]
theorem simplicialJoinInr_color (X Y : SSet.{u}) :
    simplicialJoinInr X Y ≫ simplicialJoinColor X Y =
      stdSimplex.isTerminalObj₀.from Y ≫ stdSimplex.δ (0 : Fin 2) := by
  rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  exact inr_color X Y

private theorem isPullback_of_endpoint_factorization {A B : SSet.{u}} {i : A ⟶ B} [Mono i]
    {c : B ⟶ Δ[1]} {e : Δ[0] ⟶ Δ[1]}
    (w : i ≫ c = stdSimplex.isTerminalObj₀.from A ≫ e)
    (factor : ∀ s : PullbackCone c e, ∃ a, a ≫ i = s.fst) :
    IsPullback i (stdSimplex.isTerminalObj₀.from A) c e := by
  refine IsPullback.of_isLimit' ⟨w⟩
    (PullbackCone.IsLimit.mk w (fun s ↦ (factor s).choose) (fun s ↦ (factor s).choose_spec) ?_ ?_)
  · intro s
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro s m hm _
    exact (cancel_mono i).1 (hm.trans (factor s).choose_spec.symm)

/-- The left inclusion is the strict fiber of the interval coordinate over vertex zero. -/
theorem isPullback_simplicialJoinInl_color (X Y : SSet.{u}) :
    IsPullback (simplicialJoinInl X Y) (stdSimplex.isTerminalObj₀.from X)
      (simplicialJoinColor X Y) (stdSimplex.δ (1 : Fin 2)) := by
  let : Mono (simplicialJoinInl X Y) := mono_inl X Y
  refine isPullback_of_endpoint_factorization (simplicialJoinInl_color X Y) fun s ↦ ?_
  have hs : s.fst ≫ color X Y = endpoint s.pt 0 := by
    refine s.condition.trans ((congrArg (s.snd ≫ ·) stdSimplex.δ_one_eq_const).trans ?_)
    exact SSet.comp_const _ _
  obtain ⟨a, ha⟩ := pure_left s.fst hs
  exact ⟨a, ha.symm⟩

/-- The right inclusion is the strict fiber of the interval coordinate over vertex one. -/
theorem isPullback_simplicialJoinInr_color (X Y : SSet.{u}) :
    IsPullback (simplicialJoinInr X Y) (stdSimplex.isTerminalObj₀.from Y)
      (simplicialJoinColor X Y) (stdSimplex.δ (0 : Fin 2)) := by
  let : Mono (simplicialJoinInr X Y) := mono_inr X Y
  refine isPullback_of_endpoint_factorization (simplicialJoinInr_color X Y) fun s ↦ ?_
  have hs : s.fst ≫ color X Y = endpoint s.pt 1 := by
    refine s.condition.trans ((congrArg (s.snd ≫ ·) stdSimplex.δ_zero_eq_const).trans ?_)
    exact SSet.comp_const _ _
  obtain ⟨a, ha⟩ := pure_right s.fst hs
  exact ⟨a, ha.symm⟩

-- Equality on the two fibers of the common interval map detects equality.
private theorem color_ext (f g : T ⟶ simplicialJoin X Y)
    (h : f ≫ color X Y = g ≫ color X Y)
    (test : ∀ k (a : Δ[k] ⟶ T) (i : Fin 2),
      a ≫ g ≫ color X Y = endpoint Δ[k] i → a ≫ f = a ≫ g) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨k⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.surjective z
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  apply congrArg
  let P := fun (n : ℕ) (σ τ : Δ[n] ⟶ simplicialJoin X Y) ↦
    (∀ l (b : Δ[l] ⟶ Δ[n]) (i : Fin 2),
      b ≫ τ ≫ color X Y = endpoint Δ[l] i → b ≫ σ = b ≫ τ) → σ = τ
  have hp : P k (a ≫ f) (a ≫ g) := by
    refine sameColor_induction P ?_ ?_ ?_ _ _ (by rw [Category.assoc, Category.assoc, h])
    · intro n x x' ht
      simpa using ht n (𝟙 _) 0 (by rw [Category.id_comp, Category.assoc, inl_color, pre_endpoint])
    · intro n y y' ht
      simpa using ht n (𝟙 _) 1 (by rw [Category.id_comp, Category.assoc, inr_color, pre_endpoint])
    · intro p q x x' y y' ht
      have := mono_inl X Y
      have := mono_inr X Y
      have hl := ht p (stdSimplex.map (inl' ⦋p⦌ ⦋q⦌)) 0 (by
        rw [← Category.assoc, splice_left, Category.assoc, inl_color, pre_endpoint])
      have hr := ht q (stdSimplex.map (inr' ⦋p⦌ ⦋q⦌)) 1 (by
        rw [← Category.assoc, splice_right, Category.assoc, inr_color, pre_endpoint])
      rw [splice_left, splice_left, cancel_mono] at hl
      rw [splice_right, splice_right, cancel_mono] at hr
      rw [hl, hr]
  apply hp
  intro l b i hb
  simpa only [Category.assoc] using test l (b ≫ a) i (by simpa only [Category.assoc] using hb)

/-- An endomorphism of the join fixing both inclusions fixes every simplex.
For a mixed simplex we first recover its cut, using the two blocks of the
standard-simplex join. Equality on each pure piece then determines the map. -/
theorem simplicialJoin_endomorphism_eq_id (f : simplicialJoin X Y ⟶ simplicialJoin X Y)
    (hl : simplicialJoinInl X Y ≫ f = simplicialJoinInl X Y)
    (hr : simplicialJoinInr X Y ≫ f = simplicialJoinInr X Y) : f = 𝟙 _ := by
  refine color_ext _ _ ?_ ?_
  · rw [Category.id_comp]
    apply SSet.hom_ext
    rintro ⟨⟨k⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.surjective z
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    apply congrArg
    refine sameColor_induction (fun _ b _ ↦ b ≫ f ≫ color X Y = b ≫ color X Y)
      ?_ ?_ ?_ a a rfl
    · intro n x _
      rw [← Category.assoc, Category.assoc x, hl]
    · intro n y _
      rw [← Category.assoc, Category.assoc y, hr]
    · intro p q x _ y _
      apply (cancel_epi (simplicialJoinStdIso p q).hom).1
      simp only [splice, Category.assoc, Iso.hom_inv_id_assoc]
      apply simplicialJoinStd_hom_ext
      · simp only [← Category.assoc, simplicialJoinInl_naturality]
        rw [Category.assoc x, hl]
      · simp only [← Category.assoc, simplicialJoinInr_naturality]
        rw [Category.assoc y, hr]
  · intro k a i h
    rw [Category.id_comp] at h
    rw [Category.comp_id]
    fin_cases i
    · obtain ⟨x, rfl⟩ := (pure_simplex a).1 h
      rw [Category.assoc, hl]
    · obtain ⟨y, rfl⟩ := (pure_simplex a).2 h
      rw [Category.assoc, hr]

-- Every vertex of an ordinal sum lies in one of its two blocks.
private theorem block_cases (a b : SimplexCategory) (i : Fin ((tensorObjOf a b).len + 1)) :
    (∃ j, (inl' a b).toOrderHom j = i) ∨ (∃ j, (inr' a b).toOrderHom j = i) := by
  let k := i.cast (Nat.succ_add a.len (b.len + 1)).symm
  have hi : i = k.cast (Nat.succ_add a.len (b.len + 1)) := by simp [k]
  rw [hi]
  cases k using Fin.addCases with
  | left j => exact Or.inl ⟨j, inl'_eval a b j⟩
  | right j => exact Or.inr ⟨j, inr'_eval a b j⟩

-- If a simplex has one color, every vertex belongs to that block, and
-- the inverse on that block is monotone.
private theorem through_block {k : ℕ} (l : ⦋p⦌ ⟶ ⦋n⦌) (r : ⦋q⦌ ⟶ ⦋n⦌)
    (hl : StrictMono l.toOrderHom)
    (cover : ∀ i, (∃ j, l.toOrderHom j = i) ∨ (∃ j, r.toOrderHom j = i))
    (c : (Δ[n] : SSet.{u}) ⟶ Δ[1]) (a : Δ[k] ⟶ Δ[n]) (i j : Fin 2)
    (hij : endpoint (Δ[0] : SSet.{u}) i ≠ endpoint Δ[0] j)
    (ha : a ≫ c = endpoint Δ[k] i) (hr : stdSimplex.map r ≫ c = endpoint Δ[q] j) :
    ∃ b, a = b ≫ stdSimplex.map l := by
  let f := stdSimplex.preimage a
  have hf : stdSimplex.map f = a := stdSimplex.map_preimage a
  have lifts : ∀ x, ∃ y, l.toOrderHom y = f.toOrderHom x := by
    intro x
    rcases cover (f.toOrderHom x) with ht | ⟨y, hy⟩
    · exact ht
    exfalso
    apply hij
    have hv : SimplexCategory.const ⦋0⦌ ⦋k⦌ x ≫ f =
        SimplexCategory.const ⦋0⦌ ⦋q⦌ y ≫ r := by
      rw [SimplexCategory.const_comp, SimplexCategory.const_comp, hy]
    have h := congrArg (fun t ↦ stdSimplex.map t ≫ c) hv
    rw [stdSimplex.map_comp, stdSimplex.map_comp, hf, Category.assoc,
      Category.assoc, ha, hr, pre_endpoint, pre_endpoint] at h
    exact h
  choose g hg using lifts
  have hmono : Monotone g := by
    intro x y hxy
    rw [← hl.le_iff_le, hg, hg]
    exact f.toOrderHom.monotone hxy
  let b := SimplexCategory.mkHom ⟨g, hmono⟩
  have hb : b ≫ l = f := by
    ext x
    exact congrArg Fin.val (hg x)
  exact ⟨stdSimplex.map b, by rw [← stdSimplex.map_comp, hb, hf]⟩

private theorem last_notMem_range_inl' (p q : ℕ) :
    Fin.last (p + q + 1) ∉ Set.range (inl' ⦋p⦌ ⦋q⦌).toOrderHom := by
  rintro ⟨x, hx⟩
  have hv := congrArg Fin.val hx
  simp only [inl'_eval, Fin.val_cast, Fin.val_castAdd, Fin.val_last] at hv
  omega

private theorem zero_notMem_range_inr' (p q : ℕ) :
    0 ∉ Set.range (inr' ⦋p⦌ ⦋q⦌).toOrderHom := by
  rintro ⟨x, hx⟩
  have hv := congrArg Fin.val hx
  simp only [inr'_eval, Fin.val_cast, Fin.val_natAdd, Fin.val_zero] at hv
  omega

-- An inner horn omits neither full block. The left block misses the
-- last vertex and the right block misses the first.
private theorem blocks_in_horn (p q : ℕ) (i : Fin (p + q + 1 + 1))
    (hi : 0 < i) (hj : i < Fin.last (p + q + 1)) :
    (∃ a : (Δ[p] : SSet.{u}) ⟶ Λ[p + q + 1, i],
      a ≫ Λ[p + q + 1, i].ι = stdSimplex.map (inl' ⦋p⦌ ⦋q⦌)) ∧
    (∃ b : (Δ[q] : SSet.{u}) ⟶ Λ[p + q + 1, i],
      b ≫ Λ[p + q + 1, i].ι = stdSimplex.map (inr' ⦋p⦌ ⦋q⦌)) := by
  constructor
  · refine ⟨Subcomplex.lift _ ?_, Subcomplex.lift_ι _ _⟩
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff,
      SSet.yonedaEquiv_map, mem_horn_iff_notMem_range]
    exact ⟨Fin.last _, hj.ne', last_notMem_range_inl' p q⟩
  · refine ⟨Subcomplex.lift _ ?_, Subcomplex.lift_ι _ _⟩
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff,
      SSet.yonedaEquiv_map, mem_horn_iff_notMem_range]
    exact ⟨0, hi.ne, zero_notMem_range_inr' p q⟩

private theorem color_point :
    color (Δ[0] : SSet.{u}) Δ[0] = (simplicialJoinStdIso 0 0).hom := by
  have he : point (Δ[0] : SSet.{u}) = 𝟙 Δ[0] := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [color, he]
  change simplicialJoinBifunctor.map (𝟙 _) ≫ _ = _
  rw [simplicialJoinBifunctor.map_id, Category.id_comp]

private theorem splice_color (x : Δ[p] ⟶ X) (y : Δ[q] ⟶ Y)
    (a : Δ[p] ⟶ (Δ[0] : SSet.{u})) (b : Δ[q] ⟶ (Δ[0] : SSet.{u})) :
    splice x y ≫ color X Y = splice a b ≫ color Δ[0] Δ[0] := by
  have ht : (x ×ₘ y) ≫ (point X ×ₘ point Y) = a ×ₘ b :=
    Prod.ext (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [color_point, color, splice, splice, Category.assoc, Category.assoc,
    ← Category.assoc (simplicialJoinBifunctor.map (x ×ₘ y)),
    ← simplicialJoinBifunctor.map_comp, ht]

-- Over a mixed cut, the two block restrictions determine the extension.
private theorem fill_mixed_of_blocks {U : SSet.{u}}
    (a : Δ[p] ⟶ (Δ[0] : SSet.{u})) (b : Δ[q] ⟶ (Δ[0] : SSet.{u}))
    (j : U ⟶ Δ[p + q + 1]) [Mono j]
    (l : Δ[p] ⟶ U) (r : Δ[q] ⟶ U)
    (hl : l ≫ j = stdSimplex.map (inl' ⦋p⦌ ⦋q⦌))
    (hr : r ≫ j = stdSimplex.map (inr' ⦋p⦌ ⦋q⦌))
    (f : U ⟶ simplicialJoin X Y)
    (h : f ≫ color X Y = j ≫ splice a b ≫ color Δ[0] Δ[0]) :
    ∃ σ, f = j ≫ σ := by
  let c := splice a b ≫ color Δ[0] Δ[0]
  have hlc : stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ c = endpoint Δ[p] 0 := by
    unfold c
    rw [← Category.assoc, splice_left, Category.assoc,
      inl_color, pre_endpoint]
  have hrc : stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ c = endpoint Δ[q] 1 := by
    unfold c
    rw [← Category.assoc, splice_right, Category.assoc,
      inr_color, pre_endpoint]
  obtain ⟨x, hx⟩ := pure_left (l ≫ f) (by
    rw [Category.assoc, h, ← Category.assoc, hl]; exact hlc)
  obtain ⟨y, hy⟩ := pure_right (r ≫ f) (by
    rw [Category.assoc, h, ← Category.assoc, hr]; exact hrc)
  refine ⟨splice x y, color_ext _ _ ?_ ?_⟩
  · rw [h, Category.assoc, splice_color x y a b]
  intro k z i hz
  have hc : (z ≫ j) ≫ c = endpoint Δ[k] i := by
    rw [Category.assoc, splice_color x y a b] at hz
    rw [Category.assoc]
    exact hz
  fin_cases i
  · have hs : StrictMono (inl' ⦋p⦌ ⦋q⦌).toOrderHom := by
      intro i j hij
      simpa only [Fin.lt_def, inl'_eval, Fin.val_cast, Fin.val_castAdd] using hij
    obtain ⟨w, hw⟩ := through_block (n := p + q + 1) (p := p) (q := q)
      (inl' ⦋p⦌ ⦋q⦌) (inr' ⦋p⦌ ⦋q⦌) hs (block_cases _ _) c (z ≫ j) 0 1
      (endpoints_ne 0) hc hrc
    have he : z = w ≫ l := (cancel_mono j).1 (by rw [Category.assoc, hw, ← hl])
    rw [he, Category.assoc, hx, Category.assoc, ← Category.assoc l, hl, splice_left]
  · have hs : StrictMono (inr' ⦋p⦌ ⦋q⦌).toOrderHom := by
      intro i j hij
      simpa only [Fin.lt_def, inr'_eval, Fin.val_cast, Fin.val_natAdd,
        Nat.add_lt_add_iff_left] using hij
    obtain ⟨w, hw⟩ := through_block (n := p + q + 1) (p := q) (q := p)
      (inr' ⦋p⦌ ⦋q⦌) (inl' ⦋p⦌ ⦋q⦌) hs (fun x ↦ (block_cases _ _ x).symm)
      c (z ≫ j) 1 0 (Ne.symm (endpoints_ne 0)) hc hlc
    have he : z = w ≫ r := (cancel_mono j).1 (by rw [Category.assoc, hw, ← hr])
    rw [he, Category.assoc, hy, Category.assoc, ← Category.assoc r, hr, splice_right]

private theorem fill_mixed (a : Δ[p] ⟶ (Δ[0] : SSet.{u})) (b : Δ[q] ⟶ (Δ[0] : SSet.{u}))
    {i : Fin (p + q + 1 + 1)} (hi : 0 < i) (hj : i < Fin.last (p + q + 1))
    (f : (Λ[p + q + 1, i] : SSet) ⟶ simplicialJoin X Y)
    (h : f ≫ color X Y = Λ[p + q + 1, i].ι ≫ splice a b ≫ color Δ[0] Δ[0]) :
    ∃ σ, f = Λ[p + q + 1, i].ι ≫ σ := by
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := blocks_in_horn.{u} p q i hi hj
  exact fill_mixed_of_blocks a b _ l r hl hr f h

private theorem fill_over_interval [Quasicategory X] [Quasicategory Y]
    (c : Δ[n] ⟶ simplicialJoin (Δ[0] : SSet.{u}) Δ[0])
    (i : Fin (n + 1)) (hi : 0 < i) (hj : i < Fin.last n)
    (f : (Λ[n, i] : SSet) ⟶ simplicialJoin X Y)
    (h : f ≫ color X Y = Λ[n, i].ι ≫ c ≫ color Δ[0] Δ[0]) :
    ∃ σ, f = Λ[n, i].ι ≫ σ := by
  let P := fun (k : ℕ) (s _ : Δ[k] ⟶ simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ↦
    ∀ (j : Fin (k + 1)), 0 < j → j < Fin.last k →
      ∀ φ : (Λ[k, j] : SSet) ⟶ simplicialJoin X Y,
        φ ≫ color X Y = Λ[k, j].ι ≫ s ≫ color Δ[0] Δ[0] → ∃ τ, φ = Λ[k, j].ι ≫ τ
  refine sameColor_induction P ?_ ?_ ?_ c c rfl i hi hj f h
  · intro k a _ j h₀ h₁ φ he
    rw [Category.assoc, inl_color, pre_endpoint, pre_endpoint] at he
    obtain ⟨x, hx⟩ := pure_left φ he
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h₀ h₁ x
    exact ⟨τ ≫ simplicialJoinInl X Y, by rw [hx, hτ, Category.assoc]⟩
  · intro k b _ j h₀ h₁ φ he
    rw [Category.assoc, inr_color, pre_endpoint, pre_endpoint] at he
    obtain ⟨y, hy⟩ := pure_right φ he
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h₀ h₁ y
    exact ⟨τ ≫ simplicialJoinInr X Y, by rw [hy, hτ, Category.assoc]⟩
  · intro k l a _ b _ j h₀ h₁ φ he
    exact fill_mixed a b h₀ h₁ φ he

/-- HTT Proposition 1.2.8.3 (Joyal). The join of any two quasicategories
is a quasicategory, including when either input is empty. -/
theorem quasicategory_simplicialJoin (X Y : SSet.{u}) [Quasicategory X] [Quasicategory Y] :
    Quasicategory (simplicialJoin X Y) := by
  constructor
  intro n i f hi hj
  let e := stdSimplex.isoNerve.{u} 1
  obtain ⟨g, hg⟩ := Quasicategory.hornFilling hi hj (f ≫ color X Y ≫ e.hom)
  refine fill_over_interval (g ≫ e.inv ≫ (simplicialJoinStdIso 0 0).inv) i hi hj f ?_
  rw [color_point, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, ← hg, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end

end LeanFormalizations.Quasicategories
