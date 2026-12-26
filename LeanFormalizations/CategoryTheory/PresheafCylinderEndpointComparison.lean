module

public import LeanFormalizations.CategoryTheory.PresheafRelativeCylinder

/-!
# Comparing the remaining endpoints of two homotopies

Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 5.1.5.
The actual joint union in the twice-iterated cylinder provides a filler.
Restricting that filler to the requested endpoint gives a homotopy fixed
on the original boundary.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra

universe u v

namespace LeanFormalizations.PresheafCylinder.RelativeCylinderData

variable {C : Type u} [Category.{v} C] [ModelCategory C]
variable (I : RelativeCylinderData C)

noncomputable section

/-- The endpoint indexed by `false` (zero) or `true` (one). -/
def endpointAt (ε : Bool) : 𝟭 C ⟶ I.cylinder :=
  if ε then I.endpoint₁ else I.endpoint₀

/-- The actual union of the cylinder on the boundary with one endpoint of
the ambient cylinder. -/
def endpointUnionInclusion (e : 𝟭 C ⟶ I.cylinder) {A B : C} (j : A ⟶ B) :
    pushout (e.app A) j ⟶ I.cylinder.obj B :=
  pushout.desc (I.cylinder.map j) (e.app B) (by
    simpa only [Functor.id_map] using (e.naturality j).symm)

variable (mono_cof : ∀ {X Y : C} {f : X ⟶ Y}, Mono f → Cofibration f)

include mono_cof in
/-- Fill the joint endpoint union for two maps agreeing on an acyclic subobject.
On the cylinder of that subobject the filler is the prescribed constant homotopy. -/
theorem exists_cylinderHomotopy_of_agree_on_trivialCofibration [Adhesive C]
    [FinitaryExtensive C] {U V X : C} {u : U ⟶ V} [Mono u]
    (hu : trivialCofibrations C u) [IsFibrant X] {h k : V ⟶ X} (he : u ≫ h = u ≫ k) :
    ∃ F : I.cylinder.obj V ⟶ X, I.endpoint₀.app V ≫ F = h ∧ I.endpoint₁.app V ≫ F = k ∧
      I.cylinder.map u ≫ F = I.projection.app U ≫ u ≫ h := by
  let t := I.cylinder.map u
  let b := coprod.desc (I.endpoint₀.app V) (I.endpoint₁.app V)
  let H := isPullback_coprod_desc (I.pullback₀ u) (I.pullback₁ u)
  let cmp := pushout.desc t b H.w
  have hc : trivialCofibrations C cmp :=
    @boundaryUnion_trivialCofibration C _ _ _ _ mono_cof U V _ _ _ _ _ _ u t
      (I.projection.app U) (I.projection.app V) (I.mono_map u) (I.mono_boundary V)
      (I.weakEquivalence_projection U) (I.weakEquivalence_projection V)
      hu (I.pullback₀ u) (I.pullback₁ u) (I.endpoint₀_projection U) (I.endpoint₀_projection V)
  let φ := I.projection.app U ≫ u ≫ h
  let ψ := coprod.desc h k
  have w : coprod.desc (I.endpoint₀.app U) (I.endpoint₁.app U) ≫ φ =
      coprod.map u u ≫ ψ := by
    apply coprod.hom_ext
    · simp only [φ, ψ, coprod.inl_desc_assoc, coprod.inl_map_assoc]
      rw [← Category.assoc, I.endpoint₀_projection]
      change (𝟙 U) ≫ (u ≫ h) = u ≫ coprod.inl ≫ coprod.desc h k
      simp only [Category.id_comp, coprod.inl_desc]
    · simp only [φ, ψ, coprod.inr_desc_assoc, coprod.inr_map_assoc]
      rw [← Category.assoc, I.endpoint₁_projection]
      change (𝟙 U) ≫ (u ≫ h) = u ≫ coprod.inr ≫ coprod.desc h k
      simpa only [Category.id_comp, coprod.inr_desc] using he
  let g := pushout.desc φ ψ w
  let sq : CommSq g cmp (terminal.from X) (terminal.from (I.cylinder.obj V)) :=
    ⟨terminal.hom_ext _ _⟩
  have : Cofibration cmp := (cofibration_iff _).2 hc.1
  have : WeakEquivalence cmp := (weakEquivalence_iff _).2 hc.2
  have : HasLiftingProperty cmp (terminal.from X) := inferInstance
  refine ⟨sq.lift, ?_, ?_, ?_⟩
  · have e := (coprod.inl ≫ pushout.inr _ _) ≫= sq.fac_left
    simpa only [cmp, b, g, ψ, Category.assoc, pushout.inr_desc_assoc, pushout.inr_desc,
      coprod.inl_desc_assoc, coprod.inl_desc] using e
  · have e := (coprod.inr ≫ pushout.inr _ _) ≫= sq.fac_left
    simpa only [cmp, b, g, ψ, Category.assoc, pushout.inr_desc_assoc, pushout.inr_desc,
      coprod.inr_desc_assoc, coprod.inr_desc] using e
  · have e := pushout.inl _ _ ≫= sq.fac_left
    simpa only [cmp, t, g, φ, Category.assoc, pushout.inl_desc_assoc, pushout.inl_desc] using e

private theorem compare_endpoint [Adhesive C] [FinitaryExtensive C] {A B X : C}
    (j : A ⟶ B) [Mono j] [IsFibrant X]
    (mono_cof : ∀ {P Q : C} {f : P ⟶ Q}, Mono f → Cofibration f)
    (e eOpp : 𝟭 C ⟶ I.cylinder) (h k : I.cylinder.obj B ⟶ X)
    (hOpp : IsPullback (eOpp.app A) j (I.cylinder.map j) (eOpp.app B))
    (hA : eOpp.app A ≫ I.projection.app A = 𝟙 A)
    (hB : eOpp.app B ≫ I.projection.app B = 𝟙 B)
    (hAgree : I.endpointUnionInclusion eOpp j ≫ h = I.endpointUnionInclusion eOpp j ≫ k)
    (hBoundary : j ≫ (e.app B ≫ h) = j ≫ (e.app B ≫ k)) :
    I.BoundaryHomotopic j (e.app B ≫ h) (e.app B ≫ k) := by
  let u := I.endpointUnionInclusion eOpp j
  let i := pushout.inl (eOpp.app A) j
  have hu : i ≫ u = I.cylinder.map j := pushout.inl_desc _ _ _
  have hMono : Mono (I.cylinder.map j) := I.mono_map j
  have : IsSplitMono (eOpp.app B) := .mk' ⟨I.projection.app B, hB⟩
  have : Mono u := mono_union_of_isPullback hOpp
  have : WeakEquivalence (I.projection.app A) := I.weakEquivalence_projection A
  have : WeakEquivalence (I.projection.app B) := I.weakEquivalence_projection B
  have hAcyclic : trivialCofibrations C u :=
    endpointUnion_trivialCofibration mono_cof hOpp hA hB
  obtain ⟨F, h₀, h₁, hU⟩ :=
    I.exists_cylinderHomotopy_of_agree_on_trivialCofibration mono_cof hAcyclic hAgree
  let H := I.cylinder.map (e.app B) ≫ F
  have h0N := I.endpoint₀.naturality (e.app B)
  have h1N := I.endpoint₁.naturality (e.app B)
  change e.app B ≫ I.endpoint₀.app (I.cylinder.obj B) =
      I.endpoint₀.app B ≫ I.cylinder.map (e.app B) at h0N
  change e.app B ≫ I.endpoint₁.app (I.cylinder.obj B) =
      I.endpoint₁.app B ≫ I.cylinder.map (e.app B) at h1N
  refine ⟨hBoundary, H, ?_, ?_, ?_⟩
  · change I.endpoint₀.app B ≫ (I.cylinder.map (e.app B) ≫ F) = _
    rw [← Category.assoc, ← h0N, Category.assoc, h₀]
  · change I.endpoint₁.app B ≫ (I.cylinder.map (e.app B) ≫ F) = _
    rw [← Category.assoc, ← h1N, Category.assoc, h₁]
  · have en := e.naturality j
    change j ≫ e.app B = e.app A ≫ I.cylinder.map j at en
    calc
      I.cylinder.map j ≫ H = I.cylinder.map (j ≫ e.app B) ≫ F := by
        change I.cylinder.map j ≫ (I.cylinder.map (e.app B) ≫ F) = _
        rw [Functor.map_comp, Category.assoc]
      _ = I.cylinder.map ((e.app A ≫ i) ≫ u) ≫ F := by rw [en, Category.assoc, hu]
      _ = I.cylinder.map (e.app A ≫ i) ≫ I.projection.app _ ≫ u ≫ h := by
        rw [Functor.map_comp, Category.assoc, hU]
      _ = I.projection.app A ≫ (e.app A ≫ i) ≫ u ≫ h := by
        rw [← Category.assoc, I.projection.naturality, Category.assoc]
        rfl
      _ = I.projection.app A ≫ j ≫ e.app B ≫ h := by
        rw [Category.assoc (e.app A) i, ← Category.assoc i u h, hu,
          ← Category.assoc (e.app A) (I.cylinder.map j) h, ← en, Category.assoc]

include mono_cof in
/-- Cisinski 5.1.5. If two homotopies agree on the cylinder of the boundary
together with the opposite endpoint, their remaining endpoints are homotopic
relative to the given common boundary. -/
theorem boundaryHomotopic_of_agree_on_opposite_endpoint [Adhesive C] [FinitaryExtensive C]
    {A B X : C} (j : A ⟶ B) [Mono j] [IsFibrant X] (ε : Bool)
    (h k : I.cylinder.obj B ⟶ X)
    (hAgree : I.endpointUnionInclusion (I.endpointAt (!ε)) j ≫ h =
      I.endpointUnionInclusion (I.endpointAt (!ε)) j ≫ k)
    (hBoundary : j ≫ ((I.endpointAt ε).app B ≫ h) = j ≫ ((I.endpointAt ε).app B ≫ k)) :
    I.BoundaryHomotopic j ((I.endpointAt ε).app B ≫ h) ((I.endpointAt ε).app B ≫ k) := by
  cases ε
  · exact compare_endpoint I j mono_cof I.endpoint₀ I.endpoint₁ h k (I.pullback₁ j)
      (I.endpoint₁_projection A) (I.endpoint₁_projection B) hAgree hBoundary
  · exact compare_endpoint I j mono_cof I.endpoint₁ I.endpoint₀ h k (I.pullback₀ j)
      (I.endpoint₀_projection A) (I.endpoint₀_projection B) hAgree hBoundary

end

end LeanFormalizations.PresheafCylinder.RelativeCylinderData
