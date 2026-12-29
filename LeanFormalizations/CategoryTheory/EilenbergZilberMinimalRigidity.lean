module

public import LeanFormalizations.CategoryTheory.EilenbergZilberBoundary
public import LeanFormalizations.CategoryTheory.PresheafCylinderEndpointComparison
public import LeanFormalizations.CategoryTheory.PresheafCylinderMovingBoundary

/-!
# Rigidity of minimal Eilenberg–Zilber presheaves

Cisinski, *Higher Categories and Homotopical Algebra*, Lemma 5.1.9.
An endomorphism of a minimal complex that is homotopic to its identity
in the chosen exact cylinder is an isomorphism.
-/

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra
open LeanFormalizations.PresheafCylinder
open LeanFormalizations.PresheafCylinder.RelativeCylinderData

universe u v w

namespace LeanFormalizations.EilenbergZilber

variable {A : Type u} [Category.{v} A] (E : EilenbergZilber A)
  {X : Aᵒᵖ ⥤ Type (max w v)} (f : X ⟶ X)

/-- Agreement after composition implies agreement on the actual boundary
when composition is injective on all smaller representables. -/
private theorem boundary_eq_of_comp_eq {a : A} {x y : uliftYoneda.{w}.obj a ⟶ X}
    (he : x ≫ f = y ≫ f)
    (inj : ∀ b : A, E.degree b < E.degree a →
      Function.Injective (fun s : uliftYoneda.{w}.obj b ⟶ X => s ≫ f)) :
    (E.boundary a).uliftFunctorInclusion ≫ x =
      (E.boundary a).uliftFunctorInclusion ≫ y := by
  apply NatTrans.ext
  funext b
  obtain ⟨b⟩ := b
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨⟨σ, c, hc, k, l, rfl⟩⟩ := z
  have h : uliftYoneda.{w}.map l ≫ x = uliftYoneda.{w}.map l ≫ y := inj c hc (by
    simpa only [Category.assoc] using (uliftYoneda.{w}.map l ≫= he))
  let t : (uliftYoneda.{w}.obj c).obj (op b) := ULift.up k
  exact congrArg (fun q : uliftYoneda.{w}.obj c ⟶ X => q.app (op b) t) h

/-- Smaller representable preimages give a factorization of the whole
boundary map through the actual range of the endomorphism. -/
private theorem boundary_range_le {a : A} (y : uliftYoneda.{w}.obj a ⟶ X)
    (surj : ∀ b : A, E.degree b < E.degree a →
      Function.Surjective (fun s : uliftYoneda.{w}.obj b ⟶ X => s ≫ f)) :
    Subfunctor.range ((E.boundary a).uliftFunctorInclusion ≫ y) ≤ Subfunctor.range f := by
  intro b t ht
  obtain ⟨b⟩ := b
  obtain ⟨⟨⟨σ, c, hc, k, l, rfl⟩⟩, rfl⟩ := ht
  obtain ⟨s, hs⟩ := surj c hc (uliftYoneda.{w}.map l ≫ y)
  let t : (uliftYoneda.{w}.obj c).obj (op b) := ULift.up k
  exact ⟨s.app (op b) t, congrArg (fun q : uliftYoneda.{w}.obj c ⟶ X => q.app (op b) t) hs⟩

variable [ModelCategory (Aᵒᵖ ⥤ Type (max w v))]
  (I : RelativeCylinderData (Aᵒᵖ ⥤ Type (max w v)))

private theorem sectionHomotopy_endpoint
    (e : 𝟭 (Aᵒᵖ ⥤ Type (max w v)) ⟶ I.cylinder)
    {B : Aᵒᵖ ⥤ Type (max w v)} (x : B ⟶ X) (H : I.cylinder.obj X ⟶ X) :
    e.app B ≫ I.cylinder.map x ≫ H = x ≫ e.app X ≫ H := by
  have he : x ≫ e.app X = e.app B ≫ I.cylinder.map x := e.naturality x
  exact (Category.assoc _ _ _).symm.trans ((he.symm =≫ H).trans (Category.assoc _ _ _))

private theorem sectionHomotopy_boundary
    {B D : Aᵒᵖ ⥤ Type (max w v)} (j : D ⟶ B) (x : B ⟶ X)
    (H : I.cylinder.obj X ⟶ X) :
    I.cylinder.map j ≫ I.cylinder.map x ≫ H = I.cylinder.map (j ≫ x) ≫ H :=
  (Category.assoc _ _ _).symm.trans ((I.cylinder.map_comp j x).symm =≫ H)

variable [IsFibrant X] (mono_cof : ∀ {U V : Aᵒᵖ ⥤ Type (max w v)} {i : U ⟶ V}, Mono i → Cofibration i)
  (hminimal : ∀ (a : A) (x y : uliftYoneda.{w}.obj a ⟶ X),
    I.BoundaryHomotopic (E.boundary a).uliftFunctorInclusion x y → x = y)

set_option backward.isDefEq.respectTransparency false in
include mono_cof hminimal in
private theorem comp_injective_at_representable (H : I.cylinder.obj X ⟶ X)
    (h₀ : I.endpoint₀.app X ≫ H = 𝟙 X) (h₁ : I.endpoint₁.app X ≫ H = f) :
    ∀ a : A, Function.Injective (fun s : uliftYoneda.{w}.obj a ⟶ X => s ≫ f) := by
  have step (n : ℕ) (ih : ∀ m < n, ∀ a : A, E.degree a = m →
      Function.Injective (fun s : uliftYoneda.{w}.obj a ⟶ X => s ≫ f))
      (a : A) (ha : E.degree a = n) :
      Function.Injective (fun s : uliftYoneda.{w}.obj a ⟶ X => s ≫ f) := by
    intro x y he
    change x ≫ f = y ≫ f at he
    let B := uliftYoneda.{w}.obj a
    let j : (E.boundary a).uliftFunctor.{w} ⟶ B := (E.boundary a).uliftFunctorInclusion
    let hx := I.cylinder.map x ≫ H
    let hy := I.cylinder.map y ≫ H
    have hb : j ≫ x = j ≫ y :=
      boundary_eq_of_comp_eq E f he (fun b hb => ih (E.degree b) (ha ▸ hb) b rfl)
    have hboundary : I.cylinder.map j ≫ hx = I.cylinder.map j ≫ hy :=
      (sectionHomotopy_boundary I j x H).trans
        ((congrArg (fun k => I.cylinder.map k ≫ H) hb).trans
          (sectionHomotopy_boundary I j y H).symm)
    have hendpoint : I.endpoint₁.app _ ≫ hx = I.endpoint₁.app _ ≫ hy := by
      rw [sectionHomotopy_endpoint I I.endpoint₁ x H, sectionHomotopy_endpoint I I.endpoint₁ y H,
        h₁, he]
    have hstart (s : uliftYoneda.{w}.obj a ⟶ X) :
        I.endpoint₀.app _ ≫ I.cylinder.map s ≫ H = s :=
      (sectionHomotopy_endpoint I I.endpoint₀ s H).trans
        ((s ≫= h₀).trans (Category.comp_id s))
    have hagree : I.endpointUnionInclusion I.endpoint₁ j ≫ hx =
        I.endpointUnionInclusion I.endpoint₁ j ≫ hy := by
      apply pushout.hom_ext
      · simpa only [endpointUnionInclusion, pushout.inl_desc_assoc] using hboundary
      · simpa only [endpointUnionInclusion, pushout.inr_desc_assoc] using hendpoint
    let : Mono j := inferInstanceAs (Mono (E.boundary a).uliftFunctorInclusion.{w})
    have sx : I.endpoint₀.app B ≫ hx = x := hstart x
    have sy : I.endpoint₀.app B ≫ hy = y := hstart y
    have hj : j ≫ (I.endpoint₀.app B ≫ hx) = j ≫ (I.endpoint₀.app B ≫ hy) :=
      (j ≫= sx).trans (hb.trans (j ≫= sy).symm)
    have h : I.BoundaryHomotopic j (I.endpoint₀.app B ≫ hx) (I.endpoint₀.app B ≫ hy) :=
      I.boundaryHomotopic_of_agree_on_opposite_endpoint mono_cof j false hx hy hagree hj
    rw [sx, sy] at h
    exact hminimal a x y h
  intro a
  exact Nat.strongRecOn (motive := fun n => ∀ b : A, E.degree b = n →
    Function.Injective (fun s : uliftYoneda.{w}.obj b ⟶ X => s ≫ f)) (E.degree a) step a rfl

set_option backward.isDefEq.respectTransparency false in
include mono_cof hminimal in
private theorem comp_surjective_at_representable [Mono f] (H : I.cylinder.obj X ⟶ X)
    (h₀ : I.endpoint₀.app X ≫ H = 𝟙 X) (h₁ : I.endpoint₁.app X ≫ H = f) :
    ∀ a : A, Function.Surjective (fun s : uliftYoneda.{w}.obj a ⟶ X => s ≫ f) := by
  have step (n : ℕ) (ih : ∀ m < n, ∀ a : A, E.degree a = m →
      Function.Surjective (fun s : uliftYoneda.{w}.obj a ⟶ X => s ≫ f))
      (a : A) (ha : E.degree a = n) :
      Function.Surjective (fun s : uliftYoneda.{w}.obj a ⟶ X => s ≫ f) := by
    intro y
    let B := uliftYoneda.{w}.obj a
    let j : (E.boundary a).uliftFunctor.{w} ⟶ B := (E.boundary a).uliftFunctorInclusion
    let toRange := Subfunctor.toRange f
    let z := Subfunctor.lift (j ≫ y) (boundary_range_le E f y
      (fun b hb => ih (E.degree b) (ha ▸ hb) b rfl)) ≫ inv toRange
    have hz : z ≫ f = j ≫ y := by
      calc
        _ = Subfunctor.lift (j ≫ y) _ ≫ inv toRange ≫ f := Category.assoc _ _ _
        _ = Subfunctor.lift (j ≫ y) _ ≫ (Subfunctor.range f).ι := by
          congr 1
          exact (inv toRange ≫= (Subfunctor.toRange_ι f).symm).trans
            (IsIso.inv_hom_id_assoc toRange _)
        _ = _ := Subfunctor.lift_ι _ _
    have compat : I.endpoint₁.app _ ≫ I.cylinder.map z ≫ H = j ≫ y :=
      (sectionHomotopy_endpoint I I.endpoint₁ z H).trans ((z ≫= h₁).trans hz)
    let : Mono j := inferInstanceAs (Mono (E.boundary a).uliftFunctorInclusion.{w})
    obtain ⟨K, hK₁, hKj⟩ := I.exists_homotopy_from_terminal_endpoint mono_cof j
      (I.cylinder.map z ≫ H) y compat
    let x : B ⟶ X := I.endpoint₀.app B ≫ K
    have hjx : j ≫ x = z := by
      have he : j ≫ I.endpoint₀.app _ = I.endpoint₀.app _ ≫ I.cylinder.map j :=
        I.endpoint₀.naturality j
      calc
        _ = (j ≫ I.endpoint₀.app _) ≫ K := (Category.assoc _ _ _).symm
        _ = (I.endpoint₀.app _ ≫ I.cylinder.map j) ≫ K := he =≫ K
        _ = I.endpoint₀.app _ ≫ I.cylinder.map z ≫ H :=
          (Category.assoc _ _ _).trans (I.endpoint₀.app _ ≫= hKj)
        _ = z := (sectionHomotopy_endpoint I I.endpoint₀ z H).trans
          ((z ≫= h₀).trans (Category.comp_id z))
    let hx := I.cylinder.map x ≫ H
    have hx₀ : I.endpoint₀.app B ≫ hx = x :=
      (sectionHomotopy_endpoint I I.endpoint₀ x H).trans ((x ≫= h₀).trans (Category.comp_id x))
    have hx₁ : I.endpoint₁.app B ≫ hx = x ≫ f :=
      (sectionHomotopy_endpoint I I.endpoint₁ x H).trans (x ≫= h₁)
    have hxj : I.cylinder.map j ≫ hx = I.cylinder.map z ≫ H :=
      (sectionHomotopy_boundary I j x H).trans (congrArg (fun k => I.cylinder.map k ≫ H) hjx)
    have hagree : I.endpointUnionInclusion I.endpoint₀ j ≫ hx =
        I.endpointUnionInclusion I.endpoint₀ j ≫ K := by
      apply pushout.hom_ext
      · simp only [endpointUnionInclusion, pushout.inl_desc_assoc, hxj, hKj]
      · simpa only [endpointUnionInclusion, pushout.inr_desc_assoc] using hx₀
    have hb : j ≫ (x ≫ f) = j ≫ y :=
      (Category.assoc _ _ _).symm.trans ((hjx =≫ f).trans hz)
    have hj : j ≫ (I.endpoint₁.app B ≫ hx) = j ≫ (I.endpoint₁.app B ≫ K) :=
      (j ≫= hx₁).trans (hb.trans (j ≫= hK₁).symm)
    have h : I.BoundaryHomotopic j (I.endpoint₁.app B ≫ hx) (I.endpoint₁.app B ≫ K) :=
      I.boundaryHomotopic_of_agree_on_opposite_endpoint mono_cof j true hx K hagree hj
    rw [hx₁, hK₁] at h
    exact ⟨x, hminimal a (x ≫ f) y h⟩
  intro a
  exact Nat.strongRecOn (motive := fun n => ∀ b : A, E.degree b = n →
    Function.Surjective (fun s : uliftYoneda.{w}.obj b ⟶ X => s ≫ f)) (E.degree a) step a rfl

include mono_cof hminimal in
/-- Cisinski 5.1.9. An endomorphism of a minimal Eilenberg–Zilber presheaf
homotopic to its identity is an isomorphism. -/
public theorem isIso_of_homotopy_from_id_of_minimal (H : I.cylinder.obj X ⟶ X)
    (h₀ : I.endpoint₀.app X ≫ H = 𝟙 X) (h₁ : I.endpoint₁.app X ≫ H = f) :
    IsIso f := by
  have hinj := comp_injective_at_representable E f I mono_cof hminimal H h₀ h₁
  have happ : ∀ a : A, Function.Injective (f.app (op a)) := by
    intro a x y he
    apply uliftYonedaEquiv.{w}.symm.injective
    apply hinj a
    change uliftYonedaEquiv.{w}.symm x ≫ f = uliftYonedaEquiv.{w}.symm y ≫ f
    rw [uliftYonedaEquiv_symm_comp, uliftYonedaEquiv_symm_comp, he]
  let : Mono f := (NatTrans.mono_iff_mono_app f).2 fun ⟨a⟩ =>
    (mono_iff_injective _).2 (happ a)
  have hsurj := comp_surjective_at_representable E f I mono_cof hminimal H h₀ h₁
  apply (NatTrans.isIso_iff_isIso_app f).2
  rintro ⟨a⟩
  refine (isIso_iff_bijective _).2 ⟨happ a, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hsurj a (uliftYonedaEquiv.{w}.symm y)
  exact ⟨uliftYonedaEquiv.{w} x, by
    simpa only [uliftYonedaEquiv_comp, Equiv.apply_symm_apply] using
      congrArg (uliftYonedaEquiv.{w}) hx⟩

end LeanFormalizations.EilenbergZilber
