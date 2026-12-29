module

public import RiehlVerity.InfinityCosmos.DiscreteDiagramProducts
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Data.Fintype.Option

/-!
# Nonempty finite products from binary products

[Elements, Exercise 2.3.i](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=71), printed p. 57.
A family of legs is tested after every change of parameter. This gives a
componentwise form of absolute lifting for discrete cotensors. The same
binary right adjoint assembles the finite products and the two ternary
functors. The comparison is the mate of the identity of the diagonal.

Mathlib [bicategory laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean)
and [strict laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean)
and [Kan lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean)
by Yuma Mizuno (copyright 2021–2023),
[conjugate isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L609)
by Yuma Mizuno and Joël Riou (copyright 2025 Yuma Mizuno),
[finite induction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Fintype/Option.lean#L118)
by Mario Carneiro (copyright 2017 Mario Carneiro) and
[dependent products](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Basic.lean)
and [product associativity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Prod.lean)
by Leonardo de Moura and Mario Carneiro (copyright 2015 Microsoft Corporation).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.NonemptyProducts

open HomotopyTwoCategory DiagramLimits AbsoluteLifting DiscreteDiagramProducts

noncomputable section

section Families

variable {B : Type*} [Bicategory B] {D A : B} {I : Type v}

private def Universal (d : I → (D ⟶ A)) (s : D ⟶ A) : Prop :=
  ∃ π : ∀ i, s ⟶ d i, ∀ (X : B) (h : X ⟶ D) (k : X ⟶ A),
    Function.Bijective (fun (m : k ⟶ h ≫ s) (i : I) ↦ m ≫ h ◁ π i)

private theorem component {T X : B} {δ : A ⟶ T} {p : T ⟶ A} (e : δ ≫ p = 𝟙 A)
    {s : D ⟶ A} {d : D ⟶ T} (c : s ≫ δ ⟶ d)
    {h : X ⟶ D} {k : X ⟶ A} (m : k ⟶ h ≫ s) :
    (evaluate e k).inv ≫ (m ▷ δ ≫ (α_ h s δ).hom ≫ h ◁ c) ▷ p ≫ (α_ h d p).hom =
      m ≫ h ◁ ((evaluate e s).inv ≫ c ▷ p) := by
  rw [comp_whiskerRight, ← Category.assoc, ← Category.assoc, evaluate_inv_natural]
  simp only [evaluate, Iso.trans_inv, whiskerLeftIso_inv]
  bicategory

end Families

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (A : C) {X : C} {I : Type v}

local notation "P" => fun i : I ↦ ofHom (proj K I A i)
local notation "Δ" => constant K (weight I) A

private def split (d : of X ⟶ diagrams K (weight I) A) (s : of X ⟶ of A) :
    (s ≫ Δ ⟶ d) ≃ (∀ i : I, s ⟶ d ≫ (P) i) :=
  (cells K I A X (s ≫ Δ) d).trans
    (Equiv.piCongrRight fun i ↦ Iso.homCongr (evalIso K I A X s i) (Iso.refl _))

private theorem universal_iff (d : of X ⟶ diagrams K (weight I) A) (s : of X ⟶ of A) :
    Universal (fun i : I ↦ d ≫ (P) i) s ↔
      ∃ c : s ≫ Δ ⟶ d, IsLimit K (weight I) A d s c := by
  unfold Universal
  rw [← (split K A d s).exists_congr_right]
  apply exists_congr
  intro c
  rw [IsLimit, isAbsKan_iff_bijective_rightFactor]
  apply forall_congr'
  intro Y
  apply forall_congr'
  intro h
  apply forall_congr'
  intro k
  let E := (cells K I A Y (k ≫ Δ) (h ≫ d)).trans
    (Equiv.piCongrRight fun i ↦ Iso.homCongr (evalIso K I A Y k i) (α_ h d ((P) i)))
  refine Iff.trans ?_ (Function.Bijective.of_comp_iff' E.bijective _)
  apply iff_of_eq
  congr 1
  funext m i
  change m ≫ h ◁ ((evalIso K I A X s i).inv ≫ c ▷ (P) i ≫ 𝟙 _) =
    (evalIso K I A Y k i).inv ≫ (m ▷ Δ ≫ (α_ h s Δ).hom ≫ h ◁ c) ▷ (P) i ≫ _
  rw [Category.comp_id]
  exact (component (constant_proj K I A i) c m).symm

/-- The two indices of the binary diagonal, in the hom universe. -/
abbrev Two := ULift.{v} Bool

/-- Pair two families using the actual discrete cotensor. -/
def pair (x y : of X ⟶ of A) : of X ⟶ diagrams K (weight Two) A :=
  (Equiv.ofBijective _ (objects K Two A X)).symm (fun i ↦ if i.down then y else x)

theorem pair_proj (x y : of X ⟶ of A) (i : Two.{v}) :
    pair K A x y ≫ ofHom (proj K Two A i) = if i.down then y else x :=
  congrFun ((Equiv.ofBijective _ (objects K Two A X)).apply_symm_apply
    (fun j ↦ if j.down then y else x)) i

variable {K A} {r : diagrams K (weight Two) A ⟶ of A}

/-- Apply the specified binary product functor to a pair of families. -/
def mul (r : diagrams K (weight Two) A ⟶ of A) (x y : of X ⟶ of A) : of X ⟶ of A :=
  pair K A x y ≫ r

private def twoEquiv (b : Two.{v} → Type*) :
    (∀ i, b i) ≃ b ⟨false⟩ × b ⟨true⟩ where
  toFun f := (f ⟨false⟩, f ⟨true⟩)
  invFun p
    | ⟨false⟩ => p.1
    | ⟨true⟩ => p.2
  left_inv f := by funext i; rcases i with ⟨_ | _⟩ <;> rfl
  right_inv _ := rfl

variable (a : Bicategory.Adjunction (constant K (weight Two) A) r)
include a

private theorem binary (x y : of X ⟶ of A) :
    ∃ (l : mul r x y ⟶ x) (q : mul r x y ⟶ y),
      ∀ (Y : HomotopyTwoCategory C) (h : Y ⟶ of X) (k : Y ⟶ of A),
        Function.Bijective (fun m : k ⟶ h ≫ mul r x y ↦ (m ≫ h ◁ l, m ≫ h ◁ q)) := by
  have H := (universal_iff K A (pair K A x y) (mul r x y)).2
    ⟨_, isLimit_of_adjunction a _⟩
  simp only [pair_proj] at H
  obtain ⟨π, H⟩ := H
  refine ⟨π ⟨false⟩, π ⟨true⟩, fun Y h k ↦ ?_⟩
  exact (twoEquiv (fun i ↦ k ⟶ h ≫ (if i.down then y else x))).bijective.comp (H Y h k)

omit a in
private theorem reindex {J : Type v} (e : I ≃ J) (d : J → (of X ⟶ of A)) (s : of X ⟶ of A)
    (H : Universal (d ∘ e) s) : Universal d s := by
  obtain ⟨π, H⟩ := H
  let L := Equiv.piCongrLeft (fun i ↦ s ⟶ d i) e
  refine ⟨L π, fun Y h k ↦ ?_⟩
  apply (Function.Bijective.of_comp_iff' (Equiv.piCongrLeft
    (fun i ↦ k ⟶ h ≫ d i) e).symm.bijective _).mp
  refine (congrArg Function.Bijective ?_).mpr (H Y h k)
  funext m i
  change m ≫ h ◁ (Equiv.piCongrLeft (fun j ↦ s ⟶ d j) e π (e i)) = m ≫ h ◁ π i
  rw [Equiv.piCongrLeft_apply_apply]

omit a in
private theorem single [Unique I] (d : I → (of X ⟶ of A)) :
    Universal d (d default) := by
  refine ⟨fun i ↦ eqToHom (congrArg d (Subsingleton.elim _ _)), fun Y h k ↦ ?_⟩
  apply (Function.Bijective.of_comp_iff' (Equiv.piUnique (fun i ↦ k ⟶ h ≫ d i)).bijective _).mp
  change Function.Bijective (fun m : k ⟶ h ≫ d default ↦ m ≫ h ◁ eqToHom (congrArg d
    (Subsingleton.elim default default)))
  simp only [eqToHom_refl, whiskerLeft_id, Category.comp_id]
  exact Function.bijective_id

private theorem cons (d : Option I → (of X ⟶ of A)) (s : of X ⟶ of A)
    (H : Universal (fun i ↦ d (some i)) s) : Universal d (mul r (d none) s) := by
  obtain ⟨π, H⟩ := H
  obtain ⟨l, q, b⟩ := binary a (d none) s
  refine ⟨(Equiv.piOptionEquivProd (β := fun i ↦ mul r (d none) s ⟶ d i)).symm
    (l, fun i ↦ q ≫ π i), fun Y h k ↦ ?_⟩
  apply (Function.Bijective.of_comp_iff' (Equiv.piOptionEquivProd
    (β := fun i ↦ k ⟶ h ≫ d i)).bijective _).mp
  let E := Equiv.prodCongr (Equiv.refl (k ⟶ h ≫ d none)) (Equiv.ofBijective _ (H Y h k))
  refine (congrArg Function.Bijective ?_).mpr (E.bijective.comp (b Y h k))
  funext m
  apply Prod.ext
  · rfl
  · funext i
    change m ≫ h ◁ (q ≫ π i) = (m ≫ h ◁ q) ≫ h ◁ π i
    rw [whiskerLeft_comp, Category.assoc]

private theorem existsProduct (I : Type v) [Finite I] :
    Nonempty I → ∀ d : I → (of X ⟶ of A), ∃ s, Universal d s := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro hn d
    obtain ⟨s, h⟩ := ih (hn.map e.symm) (d ∘ e)
    exact ⟨s, reindex e d s h⟩
  | h_empty => rintro ⟨⟨⟩⟩
  | @h_option I _ ih =>
    intro _ d
    cases isEmpty_or_nonempty I with
    | inl h => exact ⟨_, single d⟩
    | inr h =>
      obtain ⟨s, hs⟩ := ih h (fun i ↦ d (some i))
      exact ⟨_, cons a d s hs⟩

/-- Every nonempty finite diagonal admits a right adjoint. -/
theorem finite (I : Type v) [Finite I] [Nonempty I] :
    HasLimitsOfShape K (weight I) A := by
  rw [hasLimitsOfShape_iff]
  intro Y d
  obtain ⟨s, h⟩ := existsProduct (C := C) (X := Y) a I inferInstance
    (fun i ↦ d ≫ ofHom (proj K I A i))
  exact ⟨s, (universal_iff K A d s).mp h⟩

/-- Three indices, ordered as none, some false and some true. -/
abbrev Three := Option Two.{v}

local notation "T" => diagrams K (weight Three) A
local notation "δ" => constant K (weight Three) A
local notation "x₁" => ofHom (proj K Three A none)
local notation "x₂" => ofHom (proj K Three A (some (ULift.up false)))
local notation "x₃" => ofHom (proj K Three A (some (ULift.up true)))

omit a in
private theorem ternary (s : T ⟶ of A)
    (p : s ⟶ x₁) (q : s ⟶ x₂) (t : s ⟶ x₃)
    (H : ∀ (Y : HomotopyTwoCategory C) (h : Y ⟶ T) (k : Y ⟶ of A),
      Function.Bijective (fun m : k ⟶ h ≫ s ↦ (m ≫ h ◁ p, m ≫ h ◁ q, m ≫ h ◁ t))) :
    Nonempty (Bicategory.Adjunction δ s) := by
  let d (i : Three.{v}) := ofHom (proj K Three A i)
  have hu : Universal d s := by
    let E (b : Three.{v} → Type v) := (Equiv.piOptionEquivProd (β := b)).trans
      (Equiv.prodCongr (Equiv.refl _) (twoEquiv fun j ↦ b (some j)))
    refine ⟨(E (fun i ↦ s ⟶ d i)).symm (p, q, t), fun Y h k ↦ ?_⟩
    exact (Function.Bijective.of_comp_iff' (E (fun i ↦ k ⟶ h ≫ d i)).bijective _).mp (H Y h k)
  have he : (fun i ↦ 𝟙 T ≫ d i) = d := funext fun _ ↦ Strict.id_comp _
  rw [← he] at hu
  obtain ⟨c, hc⟩ := (universal_iff K A (𝟙 T) s).mp hu
  obtain ⟨adj, _⟩ := (isLimit_id_iff c).mp hc
  exact ⟨adj⟩

/-- The composite (x × y) × z satisfies the ternary universal property. -/
theorem left : Nonempty (Bicategory.Adjunction δ (mul r (mul r x₁ x₂) x₃)) := by
  obtain ⟨p, q, b⟩ := binary a x₁ x₂
  obtain ⟨l, t, c⟩ := binary a (mul r x₁ x₂) x₃
  refine ternary _ (l ≫ p) (l ≫ q) t fun Y h k ↦ ?_
  let E := (Equiv.prodCongr (Equiv.ofBijective _ (b Y h k)) (Equiv.refl (k ⟶ h ≫ x₃))).trans
    (Equiv.prodAssoc _ _ _)
  refine (congrArg Function.Bijective ?_).mpr (E.bijective.comp (c Y h k))
  funext m
  simp only [whiskerLeft_comp, ← Category.assoc]
  rfl

/-- The composite x × (y × z) satisfies the ternary universal property. -/
theorem right : Nonempty (Bicategory.Adjunction δ (mul r x₁ (mul r x₂ x₃))) := by
  obtain ⟨q, t, b⟩ := binary a x₂ x₃
  obtain ⟨p, l, c⟩ := binary a x₁ (mul r x₂ x₃)
  refine ternary _ p (l ≫ q) (l ≫ t) fun Y h k ↦ ?_
  let E := Equiv.prodCongr (Equiv.refl (k ⟶ h ≫ x₁)) (Equiv.ofBijective _ (b Y h k))
  refine (congrArg Function.Bijective ?_).mpr (E.bijective.comp (c Y h k))
  funext m
  simp only [whiskerLeft_comp, ← Category.assoc]
  rfl

/-- The comparison is an invertible 2-cell between functors on the entire triple cotensor. -/
def comparison (a : Bicategory.Adjunction (constant K (weight Two) A) r) :
    mul r (mul r x₁ x₂) x₃ ≅ mul r x₁ (mul r x₂ x₃) :=
  conjugateIsoEquiv (left a).some (right a).some (Iso.refl δ)

end
end LeanFormalizations.InfinityCosmos.NonemptyProducts
