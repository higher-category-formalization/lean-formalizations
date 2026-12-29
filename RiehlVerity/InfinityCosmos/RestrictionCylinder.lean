module

public import RiehlVerity.InfinityCosmos.FatJoinCones
public import RiehlVerity.InfinityCosmos.CommaCodomainLifting
public import RiehlVerity.InfinityCosmos.TransposePullback

/-!
# The left representation of cotensor restriction

Riehl and Verity, [Elements, Example 3.6.15](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=113),
pp. 99–100. Restriction along any simplicial map has a comma object
represented by the cotensor with its mapping cylinder. Using 3.6.14,
a single diagram on that cylinder encodes both a given absolute right
lift and its cell. Projection uses that same diagram after every
change of parameter. There is no uniqueness claim about representatives.

Mathlib [pullback transport and construction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L80-L372),
[pushout pasting and coproduct](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L602-L721),
[comparison of pullbacks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L165-L182)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison).
[Yoneda criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Yoneda.lean#L891-L896)
by Kim Morrison (copyright 2017). Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Enriched Limits MonoidalCategory MonoidalClosed SimplicialCategory SSet
open scoped Simplicial
universe v u
namespace LeanFormalizations.InfinityCosmos.RestrictionCylinder
noncomputable section

variable {U V : SSet.{v}} (f : U ⟶ V)

/-- Attach V to the source end of the cylinder on U. -/
abbrev shape := pushout f (SSet.ι₀ (X := U))

abbrev base : V ⟶ shape f := pushout.inl _ _
abbrev prism : U ⊗ Δ[1] ⟶ shape f := pushout.inr _ _
abbrev tip : U ⟶ shape f := SSet.ι₁ ≫ prism f

/-- The coproduct presentation in the displayed square of 3.6.15. -/
theorem ends :
    IsPushout (coprod.desc (SSet.ι₀ (X := U)) (SSet.ι₁ (X := U))) (coprod.map f (𝟙 U))
      (prism f) (coprod.desc (base f) (tip f)) := by
  refine IsPushout.of_left ?_ ?_ (IsPushout.of_coprod_inl_with_id f U)
  · rw [coprod.inl_desc, coprod.inl_desc]
    exact (IsPushout.of_hasPushout f SSet.ι₀).flip
  · apply coprod.hom_ext
    · simp only [coprod.inl_desc_assoc, coprod.inl_map_assoc, coprod.inl_desc]
      exact (pushout.condition (f := f) (g := SSet.ι₀)).symm
    · simp [tip]

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] (K : InfinityCosmos D)
    (A : D)
open SimplicialCotensor FatJoinCones

local notation "T" => K.cotensor U A
local notation "L" => K.cotensor V A
local notation "J" => K.cotensor (U ⊗ Δ[1]) A
local notation "I" => K.cotensor Δ[1] (SimplicialCotensor.obj T)
local notation "W" => K.cotensor (shape f) A
local notation "F" => restrict (L) (T) f
local notation "B" => restrict (W) (L) (base f)
local notation "Z" => restrict (W) (T) (tip f)
local notation "H" => restrict (W) (J) (prism f)
local notation "M" => comma K F (𝟙 _)

private theorem family_restrict {R S : SSet.{v}} {X : D} (i : R ⟶ S)
    (x : X ⟶ (K.cotensor S A).obj) :
    (K.cotensor R A).homEquiv X (x ≫ (K.cotensor S A).restrict (K.cotensor R A) i) =
      i ≫ (K.cotensor S A).homEquiv X x := by
  simp only [homEquiv_apply, eHomWhiskerRight_comp, eval_restrict_assoc]

private def unroll : (I).obj ⟶ (J).obj :=
  ((J).homEquiv _).symm (cylinder T (Iso.refl U) (I).eval)

private theorem unroll_apply {X : D} (x : X ⟶ (I).obj) :
    (J).homEquiv X (x ≫ unroll K A) =
      cylinder T (Iso.refl U) ((I).homEquiv X x) := by
  rw [homEquiv_apply, eHomWhiskerRight_comp, ← Category.assoc, ← homEquiv_apply,
    unroll, Equiv.apply_symm_apply, homEquiv_apply, cylinder_pre]

/-- Identify the arrow object of diagrams with diagrams on the actual cylinder. -/
def cylinderIso : (I).obj ≅ (J).obj := by
  have : IsIso (unroll (U := U) K A) := by
    apply isIso_of_yoneda_map_bijective
    intro X
    have w : (fun x : X ⟶ (I).obj ↦ x ≫ unroll K A) =
        ((J).homEquiv X).symm ∘ cylinder T (Iso.refl U) ∘ (I).homEquiv X := by
      funext x
      exact (Equiv.eq_symm_apply _).mpr (unroll_apply K A x)
    rw [w]
    exact ((J).homEquiv X).symm.bijective.comp
      ((cylinder_bijective T (Iso.refl U) X).comp ((I).homEquiv X).bijective)
  exact asIso (unroll K A)

private theorem endpoint_eq (i : Fin 2) :
    (cylinderIso (U := U) K A).hom ≫ (J).restrict (T)
      (CartesianMonoidalCategory.lift (𝟙 U) (SSet.const (stdSimplex.obj₀Equiv.symm i))) =
      (I).intervalEndpoint i := by
  apply ((T).homEquiv _).injective
  rw [family_restrict]
  change _ ≫ (J).homEquiv _ (unroll K A) = _
  rw [unroll, Equiv.apply_symm_apply]
  have h := (FatJoinCones.endpoint T (Iso.refl U) (I).eval i
    ((I).intervalEndpoint i)).mpr ((I).eval_app_interval_vertex i)
  simpa only [Iso.refl_hom, Category.id_comp] using h

private theorem small :
    IsPullback H B ((J).restrict (T) SSet.ι₀) F := by
  apply IsPullback.mk'
  · rw [← restrict_comp, ← restrict_comp]
    exact congrArg ((W).restrict (T)) (pushout.condition (f := f) (g := SSet.ι₀)).symm
  · intro X x y hx hy
    apply ((W).homEquiv X).injective
    apply pushout.hom_ext
    · rw [← family_restrict, ← family_restrict, hy]
    · rw [← family_restrict, ← family_restrict, hx]
  · intro X a b w
    have e : f ≫ (L).homEquiv X b = SSet.ι₀ ≫ (J).homEquiv X a := by
      rw [← family_restrict, ← family_restrict, w]
    refine ⟨((W).homEquiv X).symm (pushout.desc _ _ e), ?_, ?_⟩
    · apply ((J).homEquiv X).injective
      rw [family_restrict, Equiv.apply_symm_apply, prism, pushout.inr_desc]
    · apply ((L).homEquiv X).injective
      rw [family_restrict, Equiv.apply_symm_apply, base, pushout.inl_desc]

section Product

/-- The displayed pullback, with the target restriction first. -/
theorem square :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    IsPullback H (prod.lift Z B)
      (prod.lift ((J).restrict (T) SSet.ι₁) ((J).restrict (T) SSet.ι₀))
      (prod.map (𝟙 _) F) := by
  let := SimplicialBinaryProduct.hasBinaryProducts K
  have h := small f K A
  have one : H ≫ (J).restrict (T) SSet.ι₁ = Z :=
    (restrict_comp _ _ _ _ _).symm
  apply IsPullback.mk'
  · apply prod.hom_ext
    · simp [one]
    · simp [h.w]
  · intro X x y hx hy
    apply h.hom_ext hx
    simpa using congrArg (· ≫ prod.snd) hy
  · intro X a b w
    have z := congrArg (· ≫ prod.fst) w
    have s := congrArg (· ≫ prod.snd) w
    simp only [Category.assoc, prod.lift_fst, prod.map_fst, Category.comp_id,
      prod.lift_snd, prod.map_snd] at z s
    rw [← Category.assoc] at s
    refine ⟨h.lift a (b ≫ prod.snd) s, h.lift_fst _ _ _, ?_⟩
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, ← one, ← Category.assoc, h.lift_fst, z]
    · rw [Category.assoc, prod.lift_snd, h.lift_snd]

end Product

private theorem other :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    IsPullback (commaToInterval K F (𝟙 _) ≫ (cylinderIso K A).hom) (commaProjection K F (𝟙 _))
      (prod.lift ((J).restrict (T) SSet.ι₁) ((J).restrict (T) SSet.ι₀))
      (prod.map (𝟙 _) F) := by
  let := SimplicialBinaryProduct.hasBinaryProducts K
  refine (comma_isPullback K F (𝟙 _)).flip.of_iso (Iso.refl _) (cylinderIso K A)
    (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_ (by simp)
  rw [Iso.refl_hom, Category.comp_id]
  apply prod.hom_ext
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst]
    exact (endpoint_eq K A 1).symm
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd]
    exact (endpoint_eq K A 0).symm

/-- The left representation of restriction is the mapping cylinder cotensor. -/
def comparison : M ≅ (W).obj :=
  IsPullback.isoIsPullback _ _ (other f K A) (square f K A)

theorem comparison_prism :
    (comparison f K A).hom ≫ H = commaToInterval K F (𝟙 _) ≫ (cylinderIso K A).hom :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

theorem comparison_base :
    (comparison f K A).hom ≫ B = commaP0 K F (𝟙 _) := by
  let := SimplicialBinaryProduct.hasBinaryProducts K
  have e := IsPullback.isoIsPullback_hom_snd _ _ (other f K A) (square f K A)
  simpa only [Category.assoc, prod.lift_snd, commaProjection_eq_prod_lift, comparison] using
    congrArg (· ≫ prod.snd) e

theorem comparison_tip :
    (comparison f K A).hom ≫ Z = commaP1 K F (𝟙 _) := by
  let := SimplicialBinaryProduct.hasBinaryProducts K
  have e := IsPullback.isoIsPullback_hom_snd _ _ (other f K A) (square f K A)
  simpa only [Category.assoc, prod.lift_fst, commaProjection_eq_prod_lift, comparison] using
    congrArg (· ≫ prod.fst) e

/-- Evaluation on the prism of any parameterized cylinder diagram. -/
theorem read_prism {X : D} (i : X ⟶ (W).obj) :
    (J).homEquiv X (i ≫ H) = cylinder T (Iso.refl U)
      ((I).homEquiv X ((i ≫ (comparison f K A).inv) ≫ commaToInterval K F (𝟙 _))) := by
  rw [← unroll_apply, Category.assoc]
  change _ = (J).homEquiv X (_ ≫ _ ≫ (cylinderIso K A).hom)
  rw [← comparison_prism, Category.assoc, Iso.inv_hom_id_assoc]

open HomotopyTwoCategory Bicategory TransposePullback

section Transport

variable {P Q Y X : D}

private theorem identity_cell (p : of P ⟶ of Y) (x : of X ⟶ of P)
    {d : of X ⟶ of Y} (h : x ≫ p = d) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk x (eqToHom h))) ↔
    Nonempty (RightLift.IsAbsKan (RightLift.mk x (𝟙 (x ≫ p)))) := by
  subst d
  rfl

include K in
private theorem transfer (e : P ≅ Q) (p : P ⟶ Y) (q : Q ⟶ Y) (w : e.hom ≫ q = p)
    (x : of X ⟶ of P) {d : of X ⟶ of Y}
    (a : x ≫ ofHom p = d) (b : (x ≫ ofHom e.hom) ≫ ofHom q = d)
    (h : Nonempty (RightLift.IsAbsKan (RightLift.mk x (eqToHom a)))) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk (x ≫ ofHom e.hom) (eqToHom b))) := by
  rw [identity_cell _ _ a, identityLift_iff] at h
  rw [identity_cell _ _ b, identityLift_iff]
  intro R m k
  let t := k ≫ ofHom e.inv
  have j : test (ofHom e.hom ≫ ofHom q) t (m ≫ x) := by
    rw [show ofHom e.hom ≫ ofHom q = ofHom p from congrArg ofHom w]
    exact h R m t
  let := isEquivalence_postcomp K (IsRepresentableEquivalence.of_isIso e.hom) R
  let ff := Functor.FullyFaithful.ofFullyFaithful (postcomp R (ofHom e.hom))
  have l : test (ofHom q) (t ≫ ofHom e.hom) ((m ≫ x) ≫ ofHom e.hom) :=
    ((ff.map_bijective t (m ≫ x)).of_comp_iff _).mp ((test_comp _ _ _ _).mp j)
  have eq : ofHom e.inv ≫ ofHom e.hom = 𝟙 (of Q) := congrArg ofHom e.inv_hom_id
  dsimp only [t] at l
  rwa [Strict.assoc, eq, Strict.comp_id, Strict.assoc] at l

end Transport

variable {X : D}
local notation "E" => comparison f K A
local notation "p₀" => ofHom (commaP0 K F (𝟙 _))
local notation "p₁" => ofHom (commaP1 K F (𝟙 _))

private theorem back_base : (E).inv ≫ commaP0 K F (𝟙 _) = B := by
  rw [← comparison_base, Iso.inv_hom_id_assoc]

private theorem back_tip : (E).inv ≫ commaP1 K F (𝟙 _) = Z := by
  rw [← comparison_tip, Iso.inv_hom_id_assoc]

/-- The comma map of a cylinder with specified endpoints. Its interval
component is computed on the actual prism by `read_prism`. -/
@[expose] def read (i : of X ⟶ of (W).obj) {r : of X ⟶ of (L).obj}
    {d : of X ⟶ of (T).obj} (a : i ≫ ofHom B = r) (b : i ≫ ofHom Z = d) :
    CommaMap K F (𝟙 _) r d where
  hom := i ≫ ofHom (E).inv
  fac₀ := by
    rw [Strict.assoc, show ofHom (E).inv ≫ p₀ = ofHom B from congrArg ofHom (back_base f K A)]
    exact a
  fac₁ := by
    rw [Strict.assoc, show ofHom (E).inv ≫ p₁ = ofHom Z from congrArg ofHom (back_tip f K A)]
    exact b

/-- The natural transformation represented by this cylinder, transported
to its specified endpoints. -/
@[expose] def cell (i : of X ⟶ of (W).obj) {r : of X ⟶ of (L).obj}
    {d : of X ⟶ of (T).obj} (a : i ≫ ofHom B = r) (b : i ≫ ofHom Z = d) :
    r ≫ ofHom F ⟶ d :=
  commaPastedCell K F (𝟙 _) r d (read f K A i a b) ≫ (Bicategory.rightUnitor d).hom

/-- One cylinder encodes both the given lift and the given lifting cell. -/
theorem named (d : X ⟶ (T).obj) {r : of X ⟶ of (L).obj} {ρ : r ≫ ofHom F ⟶ ofHom d}
    (h : RightLift.IsAbsKan (RightLift.mk r ρ)) :
    ∃ (i : of X ⟶ of (W).obj) (a : i ≫ ofHom B = r) (b : i ≫ ofHom Z = ofHom d),
      cell f K A i a b = ρ ∧
      Nonempty (RightLift.IsAbsKan (RightLift.mk i (eqToHom b))) := by
  obtain ⟨x, hx, u⟩ := CommaCodomainLifting.named K F d h
  let i := x.hom ≫ ofHom (E).hom
  have a : i ≫ ofHom B = r := by
    unfold i
    rw [Strict.assoc, show ofHom (E).hom ≫ ofHom B = p₀ from congrArg ofHom (comparison_base f K A)]
    exact x.fac₀
  have b : i ≫ ofHom Z = ofHom d := by
    unfold i
    rw [Strict.assoc, show ofHom (E).hom ≫ ofHom Z = p₁ from congrArg ofHom (comparison_tip f K A)]
    exact x.fac₁
  refine ⟨i, a, b, ?_, transfer K (E) _ _ (comparison_tip f K A) x.hom x.fac₁ b u⟩
  have e : read f K A i a b = x := by
    have l : i ≫ ofHom (E).inv = x.hom := by
      unfold i
      rw [Strict.assoc, show ofHom (E).hom ≫ ofHom (E).inv = 𝟙 (of M) from
        congrArg ofHom (E).hom_inv_id, Strict.comp_id]
    have ext {y z : CommaMap K F (𝟙 _) r (ofHom d)} (eq : y.hom = z.hom) : y = z := by
      cases y
      cases z
      congr
    exact ext l
  rw [cell, e, hx]
  exact (Iso.eq_comp_inv (Bicategory.rightUnitor (ofHom d))).mp rfl

private theorem projected {R S : D} (g : R ⟶ S) (d : of X ⟶ of S) {r : of X ⟶ of R}
    (x : CommaMap K g (𝟙 _) r d)
    (h : RightLift.IsAbsKan (RightLift.mk x.hom (eqToHom x.fac₁))) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk r
      (commaPastedCell K g (𝟙 _) r d x ≫ (Bicategory.rightUnitor d).hom))) := by
  rcases x with ⟨j, rfl, rfl⟩
  have t := CommaCodomainLifting.project K g _ h
  simp only [commaPastedCell, Strict.associator_eqToIso, Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans] at t ⊢
  erw [Category.assoc]
  exact t

/-- Any absolute cylinder lift projects to an absolute lift along restriction
with its own base and its own cylinder transformation. -/
theorem project (d : X ⟶ (T).obj) (i : of X ⟶ of (W).obj) (b : i ≫ ofHom Z = ofHom d)
    (h : RightLift.IsAbsKan (RightLift.mk i (eqToHom b))) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk (i ≫ ofHom B) (cell f K A i rfl b))) := by
  let x := read f K A i rfl b
  obtain ⟨l⟩ := transfer K (E).symm _ _ (back_tip f K A) i b x.fac₁ ⟨h⟩
  exact projected K F (ofHom d) x l

end

end LeanFormalizations.InfinityCosmos.RestrictionCylinder
