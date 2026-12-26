module

public import LeanFormalizations.CategoryTheory.PresheafRelativeCylinder
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Homotopies with prescribed moving boundary

The corrected double-cylinder construction for Cisinski, *Higher Categories
and Homotopical Algebra*, Theorem 5.1.7, physical PDF page 205.
The overlapping faces and their compatible values are recorded in
[the source erratum](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4278).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe u v

namespace LeanFormalizations.PresheafCylinder.RelativeCylinderData

variable {C : Type u} [Category.{v} C] [ModelCategory C] [Adhesive C]
  (I : RelativeCylinderData C)
  (mono_cof : ∀ {U V : C} {f : U ⟶ V}, Mono f → Cofibration f)

include mono_cof in
private theorem exists_homotopy_from_endpoint {A B X : C} [IsFibrant X]
    (j : A ⟶ B) [Mono j] (e : 𝟭 C ⟶ I.cylinder)
    (h : IsPullback (e.app A) j (I.cylinder.map j) (e.app B))
    (hA : e.app A ≫ I.projection.app A = 𝟙 A)
    (hB : e.app B ≫ I.projection.app B = 𝟙 B)
    (onBoundary : I.cylinder.obj A ⟶ X) (atEndpoint : B ⟶ X)
    (compat : e.app A ≫ onBoundary = j ≫ atEndpoint) :
    ∃ L : I.cylinder.obj B ⟶ X,
      e.app B ≫ L = atEndpoint ∧ I.cylinder.map j ≫ L = onBoundary := by
  let k := pushout.desc (I.cylinder.map j) (e.app B) h.w
  let q := pushout.desc onBoundary atEndpoint compat
  let : Mono (I.cylinder.map j) := I.mono_map j
  let : WeakEquivalence (I.projection.app A) := I.weakEquivalence_projection A
  let : WeakEquivalence (I.projection.app B) := I.weakEquivalence_projection B
  have hk := endpointUnion_trivialCofibration mono_cof h hA hB
  have : HasLiftingProperty k (terminal.from X) :=
    MorphismProperty.hasLiftingProperty_of_wfs _ _ hk (mem_fibrations _)
  let sq : CommSq q k (terminal.from X) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  exact ⟨sq.lift,
    by simpa only [k, q, pushout.inr_desc, pushout.inr_desc_assoc] using
      ((pushout.inr _ _) ≫= sq.fac_left),
    by simpa only [k, q, pushout.inl_desc, pushout.inl_desc_assoc] using
      ((pushout.inl _ _) ≫= sq.fac_left)⟩

include mono_cof in
/-- Extend a specified homotopy on a monomorphism from a compatible initial endpoint. -/
theorem exists_homotopy_from_initial_endpoint {A B X : C} [IsFibrant X] (j : A ⟶ B) [Mono j]
    (onBoundary : I.cylinder.obj A ⟶ X) (atStart : B ⟶ X)
    (compat : I.endpoint₀.app A ≫ onBoundary = j ≫ atStart) :
    ∃ L : I.cylinder.obj B ⟶ X,
      I.endpoint₀.app B ≫ L = atStart ∧ I.cylinder.map j ≫ L = onBoundary :=
  I.exists_homotopy_from_endpoint mono_cof j I.endpoint₀ (I.pullback₀ j)
    (I.endpoint₀_projection A) (I.endpoint₀_projection B) onBoundary atStart compat

include mono_cof in
/-- Extend a specified homotopy on a monomorphism from a compatible terminal endpoint. -/
theorem exists_homotopy_from_terminal_endpoint {A B X : C} [IsFibrant X] (j : A ⟶ B) [Mono j]
    (onBoundary : I.cylinder.obj A ⟶ X) (atEnd : B ⟶ X)
    (compat : I.endpoint₁.app A ≫ onBoundary = j ≫ atEnd) :
    ∃ L : I.cylinder.obj B ⟶ X,
      I.endpoint₁.app B ≫ L = atEnd ∧ I.cylinder.map j ≫ L = onBoundary :=
  I.exists_homotopy_from_endpoint mono_cof j I.endpoint₁ (I.pullback₁ j)
    (I.endpoint₁_projection A) (I.endpoint₁_projection B) onBoundary atEnd compat

set_option backward.isDefEq.respectTransparency false in
include mono_cof in
/-- Append a homotopy fixed on the final boundary while retaining the original moving boundary.
This is the corrected double-cylinder construction in the proof of Cisinski 5.1.7. -/
theorem exists_append_homotopy_with_moving_boundary [FinitaryExtensive C]
    [PreservesColimitsOfShape WalkingSpan I.cylinder]
    [PreservesColimitsOfShape (Discrete WalkingPair) I.cylinder]
    {A B X : C} [IsFibrant X] (j : A ⟶ B) [Mono j]
    (H K : I.cylinder.obj B ⟶ X) (ell : I.cylinder.obj A ⟶ X)
    (hH : I.cylinder.map j ≫ H = ell)
    (hK₀ : I.endpoint₀.app B ≫ K = I.endpoint₁.app B ≫ H)
    (hKj : I.cylinder.map j ≫ K = I.projection.app A ≫ I.endpoint₁.app A ≫ ell) :
    ∃ L : I.cylinder.obj B ⟶ X,
      I.endpoint₀.app B ≫ L = I.endpoint₀.app B ≫ H ∧
      I.endpoint₁.app B ≫ L = I.endpoint₁.app B ≫ K ∧ I.cylinder.map j ≫ L = ell := by
  let J := I.cylinder
  let e₀ := I.endpoint₀
  let e₁ := I.endpoint₁
  let p := I.projection
  have nat₀ {V W : C} (f : V ⟶ W) : f ≫ e₀.app W = e₀.app V ≫ J.map f :=
    I.endpoint₀.naturality f
  have nat₁ {V W : C} (f : V ⟶ W) : f ≫ e₁.app W = e₁.app V ≫ J.map f :=
    I.endpoint₁.naturality f
  have natp {V W : C} (f : V ⟶ W) : J.map f ≫ p.app W = p.app V ≫ f :=
    I.projection.naturality f
  have ep₀ (V : C) : e₀.app V ≫ p.app V = 𝟙 V := I.endpoint₀_projection V
  have ep₁ (V : C) : e₁.app V ≫ p.app V = 𝟙 V := I.endpoint₁_projection V
  let a := coprod.desc (e₀.app A) (e₁.app A)
  let b := coprod.desc (e₀.app B) (e₁.app B)
  let d := coprod.map j j
  let pull := isPullback_coprod_desc (I.pullback₀ j) (I.pullback₁ j)
  let k := pushout.desc (J.map j) b pull.w
  let i₁ := pushout.inl a d
  let i₂ := pushout.inr a d
  let : Mono (J.map j) := I.mono_map j
  have hmono : Mono (coprod.desc (I.endpoint₀.app B) (I.endpoint₁.app B)) :=
    I.mono_boundary B
  let : Mono k := @mono_cylinderBoundaryUnion C _ _ _ _ _ A B _ _ j (I.cylinder.map j)
    (I.endpoint₀.app A) (I.endpoint₁.app A) (I.endpoint₀.app B) (I.endpoint₁.app B)
    (I.mono_map j) hmono (I.pullback₀ j) (I.pullback₁ j)
  let inner := (IsPushout.of_hasPushout a d).map J
  let endpoints := isColimitOfHasBinaryCoproductOfPreservesColimit J B B
  let endpointsA := isColimitOfHasBinaryCoproductOfPreservesColimit J A A
  let tube := p.app (J.obj A) ≫ ell
  let x := e₀.app B ≫ H
  let sides := endpoints.desc (BinaryCofan.mk (p.app B ≫ x) K)
  have side₀ : J.map (coprod.inl : B ⟶ B ⨿ B) ≫ sides = p.app B ≫ x :=
    endpoints.fac _ ⟨WalkingPair.left⟩
  have side₁ : J.map (coprod.inr : B ⟶ B ⨿ B) ≫ sides = K :=
    endpoints.fac _ ⟨WalkingPair.right⟩
  have comp : J.map a ≫ tube = J.map d ≫ sides := by
    apply BinaryCofan.IsColimit.hom_ext endpointsA
    · change J.map (coprod.inl : A ⟶ A ⨿ A) ≫ J.map a ≫ tube =
        J.map (coprod.inl : A ⟶ A ⨿ A) ≫ J.map d ≫ sides
      rw [← J.map_comp_assoc, ← J.map_comp_assoc, show (coprod.inl : A ⟶ A ⨿ A) ≫ a = e₀.app A from coprod.inl_desc ..,
        coprod.inl_map, J.map_comp, Category.assoc, side₀]
      calc
        _ = (J.map (e₀.app A) ≫ p.app (J.obj A)) ≫ ell := (Category.assoc _ _ _).symm
        _ = (p.app A ≫ e₀.app A) ≫ ell := natp (e₀.app A) =≫ ell
        _ = p.app A ≫ e₀.app A ≫ J.map j ≫ H := by rw [Category.assoc, hH]
        _ = p.app A ≫ (e₀.app A ≫ J.map j) ≫ H := by rw [Category.assoc]
        _ = p.app A ≫ (j ≫ e₀.app B) ≫ H :=
          congrArg (fun z : A ⟶ J.obj B => p.app A ≫ z ≫ H) (nat₀ j).symm
        _ = (p.app A ≫ j) ≫ x := by simp only [x, Category.assoc]
        _ = (J.map j ≫ p.app B) ≫ x := (natp j).symm =≫ x
        _ = _ := Category.assoc _ _ _
    · change J.map (coprod.inr : A ⟶ A ⨿ A) ≫ J.map a ≫ tube =
        J.map (coprod.inr : A ⟶ A ⨿ A) ≫ J.map d ≫ sides
      rw [← J.map_comp_assoc, ← J.map_comp_assoc, show (coprod.inr : A ⟶ A ⨿ A) ≫ a = e₁.app A from coprod.inr_desc ..,
        coprod.inr_map, J.map_comp, Category.assoc, side₁]
      dsimp only [tube]
      rw [← Category.assoc, natp, Category.assoc, hKj]
  let U := inner.desc tube sides comp
  have hu₁ : J.map i₁ ≫ U = tube := inner.inl_desc tube sides comp
  have hu₂ : J.map i₂ ≫ U = sides := inner.inr_desc tube sides comp
  have hk₁ : i₁ ≫ k = J.map j := pushout.inl_desc _ _ _
  have hk₂ : i₂ ≫ k = b := pushout.inr_desc _ _ _
  have compat : e₀.app _ ≫ U = k ≫ H := by
    apply pushout.hom_ext
    · change i₁ ≫ e₀.app _ ≫ U = i₁ ≫ k ≫ H
      calc
        _ = (i₁ ≫ e₀.app _) ≫ U := (Category.assoc _ _ _).symm
        _ = (e₀.app (J.obj A) ≫ J.map i₁) ≫ U := nat₀ i₁ =≫ U
        _ = e₀.app (J.obj A) ≫ tube := (Category.assoc _ _ _).trans (e₀.app _ ≫= hu₁)
        _ = (e₀.app (J.obj A) ≫ p.app (J.obj A)) ≫ ell := (Category.assoc _ _ _).symm
        _ = 𝟙 (J.obj A) ≫ ell := ep₀ (J.obj A) =≫ ell
        _ = ell := Category.id_comp _
        _ = (i₁ ≫ k) ≫ H := hH.symm.trans (hk₁.symm =≫ H)
        _ = _ := Category.assoc _ _ _
    · change i₂ ≫ e₀.app _ ≫ U = i₂ ≫ k ≫ H
      have sidesAtStart : e₀.app (B ⨿ B) ≫ sides = b ≫ H := by
        apply coprod.hom_ext
        · calc
            _ = (coprod.inl ≫ e₀.app (B ⨿ B)) ≫ sides := (Category.assoc _ _ _).symm
            _ = e₀.app B ≫ p.app B ≫ x := by rw [nat₀, Category.assoc, side₀]
            _ = _ := by rw [← Category.assoc, ep₀]; exact (Category.id_comp x).trans (coprod.inl_desc_assoc ..).symm
        · calc
            _ = (coprod.inr ≫ e₀.app (B ⨿ B)) ≫ sides := (Category.assoc _ _ _).symm
            _ = e₀.app B ≫ K := by rw [nat₀, Category.assoc, side₁]
            _ = _ := hK₀.trans (coprod.inr_desc_assoc ..).symm
      calc
        _ = (i₂ ≫ e₀.app _) ≫ U := (Category.assoc _ _ _).symm
        _ = (e₀.app (B ⨿ B) ≫ J.map i₂) ≫ U := nat₀ i₂ =≫ U
        _ = e₀.app (B ⨿ B) ≫ sides := (Category.assoc _ _ _).trans (e₀.app _ ≫= hu₂)
        _ = b ≫ H := sidesAtStart
        _ = (i₂ ≫ k) ≫ H := hk₂.symm =≫ H
        _ = _ := Category.assoc _ _ _
  obtain ⟨G, _, hG⟩ := exists_homotopy_from_initial_endpoint I mono_cof k U H compat
  let L := e₁.app (J.obj B) ≫ G
  have hL : k ≫ L = e₁.app _ ≫ U := by
    change k ≫ e₁.app (J.obj B) ≫ G = _
    rw [← Category.assoc, nat₁, Category.assoc, hG]
  have left : J.map j ≫ L = ell := by
    calc
      _ = i₁ ≫ k ≫ L := by rw [← hk₁, Category.assoc]
      _ = (i₁ ≫ e₁.app _) ≫ U := ((i₁ ≫= hL).trans (Category.assoc _ _ _).symm)
      _ = (e₁.app (J.obj A) ≫ J.map i₁) ≫ U := nat₁ i₁ =≫ U
      _ = e₁.app (J.obj A) ≫ tube := (Category.assoc _ _ _).trans (e₁.app _ ≫= hu₁)
      _ = (e₁.app (J.obj A) ≫ p.app (J.obj A)) ≫ ell := (Category.assoc _ _ _).symm
      _ = 𝟙 (J.obj A) ≫ ell := ep₁ (J.obj A) =≫ ell
      _ = ell := Category.id_comp _
  have right : b ≫ L = e₁.app _ ≫ sides := by
    calc
      _ = i₂ ≫ k ≫ L := by rw [← hk₂, Category.assoc]
      _ = (i₂ ≫ e₁.app _) ≫ U := ((i₂ ≫= hL).trans (Category.assoc _ _ _).symm)
      _ = (e₁.app (B ⨿ B) ≫ J.map i₂) ≫ U := nat₁ i₂ =≫ U
      _ = e₁.app (B ⨿ B) ≫ sides := (Category.assoc _ _ _).trans (e₁.app _ ≫= hu₂)
  have face (t : B ⟶ B ⨿ B) : t ≫ b ≫ L = e₁.app B ≫ J.map t ≫ sides := by
    rw [right, ← Category.assoc, nat₁, Category.assoc]
  refine ⟨L, ?_, ?_, left⟩
  · have h := face coprod.inl
    rw [side₀, ← Category.assoc (e₁.app B), ep₁ B] at h
    change coprod.inl ≫ b ≫ L = (𝟙 B) ≫ x at h
    simpa only [b, coprod.inl_desc_assoc, Category.id_comp] using h
  · have h := face coprod.inr
    rw [side₁] at h
    simpa only [b, coprod.inr_desc_assoc] using h

end LeanFormalizations.PresheafCylinder.RelativeCylinderData
