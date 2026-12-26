module

public import LeanFormalizations.CategoryTheory.EilenbergZilberBoundaryLifting
public import LeanFormalizations.CategoryTheory.PresheafCylinderEndpointComparison

/-!
# Retractions onto minimal models

Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 5.1.8.
Every retraction of a fibrant presheaf onto a minimal model is a trivial
fibration. The endpoint argument constructs lifts against the actual
representable boundaries.
-/

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra
open LeanFormalizations.PresheafCylinder
open LeanFormalizations.PresheafCylinder.RelativeCylinderData

universe u v w

namespace LeanFormalizations.EilenbergZilber

set_option backward.isDefEq.respectTransparency false in
private theorem boundary_lifts_for_retraction
    {C : Type u} [Category.{v} C] [ModelCategory C] [Adhesive C] [FinitaryExtensive C]
    (I : RelativeCylinderData C)
    (mono_cof : ∀ {X Y : C} {f : X ⟶ Y}, Mono f → Cofibration f)
    {D B S X : C} [IsFibrant X] (j : D ⟶ B) [Mono j]
    (i : S ⟶ X) (r : X ⟶ S) (hr : i ≫ r = 𝟙 S)
    (H : I.cylinder.obj X ⟶ X)
    (h₀ : I.endpoint₀.app X ≫ H = r ≫ i)
    (h₁ : I.endpoint₁.app X ≫ H = 𝟙 X)
    (hminimal : ∀ x y : B ⟶ S, I.BoundaryHomotopic j x y → x = y) :
    HasLiftingProperty j r where
  sq_hasLift {f g} sq := by
    let ell := I.cylinder.map f ≫ H
    have hcompat : I.endpoint₀.app D ≫ ell = j ≫ g ≫ i := by
      rw [← Category.assoc, ← I.endpoint₀.naturality, Functor.id_map, Category.assoc, h₀,
        ← Category.assoc, sq.w, Category.assoc]
    obtain ⟨K, hK₀, hKj⟩ := I.exists_homotopy_from_initial_endpoint mono_cof j ell (g ≫ i) hcompat
    let w := I.endpoint₁.app B ≫ K
    have end_naturality {U V : C} (k : U ⟶ V) :
        k ≫ I.endpoint₁.app V = I.endpoint₁.app U ≫ I.cylinder.map k :=
      I.endpoint₁.naturality k
    have hw : j ≫ w = f := by
      change j ≫ I.endpoint₁.app B ≫ K = f
      rw [← Category.assoc, end_naturality j, Category.assoc, hKj]
      change I.endpoint₁.app D ≫ I.cylinder.map f ≫ H = f
      rw [← Category.assoc, ← end_naturality f, Category.assoc, h₁]
      exact Category.comp_id f
    let M := I.cylinder.map w ≫ H
    have hM₀ : I.endpoint₀.app B ≫ M = w ≫ r ≫ i := by
      rw [← Category.assoc, ← I.endpoint₀.naturality, Functor.id_map, Category.assoc, h₀]
    have hM₁ : I.endpoint₁.app B ≫ M = w := by
      change I.endpoint₁.app B ≫ I.cylinder.map w ≫ H = w
      calc
        _ = (I.endpoint₁.app B ≫ I.cylinder.map w) ≫ H := (Category.assoc _ _ _).symm
        _ = (w ≫ I.endpoint₁.app X) ≫ H := (end_naturality w).symm =≫ H
        _ = w ≫ 𝟙 X := (Category.assoc _ _ _).trans (w ≫= h₁)
        _ = w := Category.comp_id _
    have hMj : I.cylinder.map j ≫ M = ell := by
      rw [← I.cylinder.map_comp_assoc, hw]
    have hagree :
        I.endpointUnionInclusion (I.endpointAt (!false)) j ≫ K =
          I.endpointUnionInclusion (I.endpointAt (!false)) j ≫ M := by
      change I.endpointUnionInclusion I.endpoint₁ j ≫ K =
        I.endpointUnionInclusion I.endpoint₁ j ≫ M
      apply pushout.hom_ext
      · simp only [endpointUnionInclusion, pushout.inl_desc_assoc, hKj, hMj]
      · simp only [endpointUnionInclusion, pushout.inr_desc_assoc, hM₁, w]
    have hb : j ≫ (I.endpointAt false).app B ≫ K = j ≫ (I.endpointAt false).app B ≫ M := by
      change j ≫ I.endpoint₀.app B ≫ K = j ≫ I.endpoint₀.app B ≫ M
      rw [hK₀, hM₀, ← Category.assoc j g, ← Category.assoc j w, hw,
        ← Category.assoc f r, sq.w]
    obtain ⟨_, N, hN₀, hN₁, hNj⟩ :=
      I.boundaryHomotopic_of_agree_on_opposite_endpoint mono_cof j false K M hagree hb
    change I.endpoint₀.app B ≫ N = I.endpoint₀.app B ≫ K at hN₀
    change I.endpoint₁.app B ≫ N = I.endpoint₀.app B ≫ M at hN₁
    change I.cylinder.map j ≫ N = I.projection.app D ≫ j ≫ I.endpoint₀.app B ≫ K at hNj
    rw [hK₀] at hN₀ hNj
    rw [hM₀] at hN₁
    have hhom : I.BoundaryHomotopic j g (w ≫ r) := by
      refine ⟨sq.w.symm.trans (by rw [← Category.assoc, hw]), N ≫ r, ?_, ?_, ?_⟩
      · rw [← Category.assoc, hN₀, Category.assoc, hr, Category.comp_id]
      · calc
          _ = (w ≫ r ≫ i) ≫ r := (Category.assoc _ _ _).symm.trans (hN₁ =≫ r)
          _ = w ≫ r ≫ (i ≫ r) := by simp only [Category.assoc]
          _ = _ := by rw [hr]; exact w ≫= Category.comp_id r
      · rw [← Category.assoc, hNj, Category.assoc, Category.assoc, Category.assoc, hr, Category.comp_id]
    exact ⟨⟨⟨w, hw, (hminimal g (w ≫ r) hhom).symm⟩⟩⟩

variable {A : Type u} [Category.{v} A] [ModelCategory (Aᵒᵖ ⥤ Type (max w v))]

/-- Cisinski 5.1.8. Every retraction onto a minimal model of a fibrant
Eilenberg–Zilber presheaf is a trivial fibration. -/
public theorem trivialFibration_of_minimalModel_retraction (E : EilenbergZilber A)
    (I : RelativeCylinderData (Aᵒᵖ ⥤ Type (max w v)))
    (cof_mono : ∀ {U V : Aᵒᵖ ⥤ Type (max w v)} (f : U ⟶ V), Cofibration f ↔ Mono f)
    {S X : Aᵒᵖ ⥤ Type (max w v)} [IsFibrant X]
    (i : S ⟶ X) (hi : trivialCofibrations _ i)
    (hminimal : ∀ (a : A) (x y : uliftYoneda.{w}.obj a ⟶ S),
      I.BoundaryHomotopic (E.boundary a).uliftFunctorInclusion x y → x = y)
    (r : X ⟶ S) (hr : i ≫ r = 𝟙 S) :
    trivialFibrations _ r := by
  let : Mono i := (cof_mono i).mp ((cofibration_iff i).2 hi.1)
  have mono_cof {U V : Aᵒᵖ ⥤ Type (max w v)} {f : U ⟶ V} (hf : Mono f) : Cofibration f :=
    (cof_mono f).mpr hf
  have he : i ≫ r ≫ i = i ≫ 𝟙 X := by
    rw [← Category.assoc, hr]
    exact (Category.id_comp i).trans (Category.comp_id i).symm
  obtain ⟨H, h₀, h₁, _⟩ := I.exists_cylinderHomotopy_of_agree_on_trivialCofibration mono_cof hi he
  have hboundary (a : A) : HasLiftingProperty (E.boundary a).uliftFunctorInclusion.{w} r :=
    boundary_lifts_for_retraction I mono_cof _ i r hr H h₀ h₁ (hminimal a)
  rw [← MorphismProperty.rlp_eq_of_wfs (cofibrations _) (trivialFibrations _)]
  intro U V j hj
  let : Mono j := (cof_mono j).mp ((cofibration_iff j).2 hj)
  exact E.hasLiftingProperty_mono_of_boundary r hboundary j

/-- A minimal model of a fibrant presheaf has a retraction, and the retraction
obtained by lifting against the terminal map is a trivial fibration. -/
public theorem exists_trivialFibration_retraction_of_minimalModel (E : EilenbergZilber A)
    (I : RelativeCylinderData (Aᵒᵖ ⥤ Type (max w v)))
    (cof_mono : ∀ {U V : Aᵒᵖ ⥤ Type (max w v)} (f : U ⟶ V), Cofibration f ↔ Mono f)
    {S X : Aᵒᵖ ⥤ Type (max w v)} [IsFibrant S] [IsFibrant X]
    (i : S ⟶ X) (hi : trivialCofibrations _ i)
    (hminimal : ∀ (a : A) (x y : uliftYoneda.{w}.obj a ⟶ S),
      I.BoundaryHomotopic (E.boundary a).uliftFunctorInclusion x y → x = y) :
    ∃ r : X ⟶ S, i ≫ r = 𝟙 S ∧ trivialFibrations _ r := by
  let : HasLiftingProperty i (terminal.from S) :=
    MorphismProperty.hasLiftingProperty_of_wfs _ _ hi (mem_fibrations _)
  let square : CommSq (𝟙 S) i (terminal.from S) (terminal.from X) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  exact ⟨square.lift, square.fac_left,
    E.trivialFibration_of_minimalModel_retraction I cof_mono i hi hminimal square.lift square.fac_left⟩

end LeanFormalizations.EilenbergZilber
