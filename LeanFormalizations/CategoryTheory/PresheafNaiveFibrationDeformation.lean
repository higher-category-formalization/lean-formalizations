module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Dual strong deformation retracts and naive fibrations

Cisinski, *Higher Categories and Homotopical Algebra*, Lemma 2.4.27.
The proof uses the right lifting properties from Definitions 2.4.16 and 2.4.18.
The chosen class of anodyne extensions contains the terminal endpoint unions
by axiom An1 of Definition 2.4.11.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

universe u v

namespace LeanFormalizations.PresheafCylinder

variable {C : Type u} [Category.{v} C]

/-- The union of the cylinder on the domain with the chosen endpoint on the
codomain, formed before equipping the category with any model structure. -/
noncomputable abbrev endpointPrismInclusion [HasPushouts C] {I : C ⥤ C}
    (e : 𝟭 C ⟶ I) {K L : C} (i : K ⟶ L) : pushout (e.app K) i ⟶ I.obj L :=
  pushout.desc (I.map i) (e.app L) (by
    simpa only [Functor.id_map] using (e.naturality i).symm)

/-- A section and a homotopy from the identity to the composite with that
section, over the projection to the base of `p`. -/
def IsDualStrongDeformationRetract {I : C ⥤ C}
    (e₀ e₁ : 𝟭 C ⟶ I) (π : I ⟶ 𝟭 C) {X Y : C} (p : X ⟶ Y) : Prop :=
  ∃ (s : Y ⟶ X) (k : I.obj X ⟶ X),
    s ≫ p = 𝟙 Y ∧ e₀.app X ≫ k = 𝟙 X ∧ e₁.app X ≫ k = p ≫ s ∧
      k ≫ p = π.app X ≫ p

/-- A map lifting against all monomorphisms is a dual strong deformation
retract when the initial map and the joint endpoint inclusion are monic. -/
theorem isDualStrongDeformationRetract_of_monomorphisms_rlp
    [HasInitial C] [InitialMonoClass C] [HasBinaryCoproducts C]
    {I : C ⥤ C} (e₀ e₁ : 𝟭 C ⟶ I) (π : I ⟶ 𝟭 C)
    {X Y : C} {p : X ⟶ Y} (hp : (monomorphisms C).rlp p)
    (h₀ : e₀.app X ≫ π.app X = 𝟙 X) (h₁ : e₁.app X ≫ π.app X = 𝟙 X)
    (hEndpoints : Mono (coprod.desc (e₀.app X) (e₁.app X))) :
    IsDualStrongDeformationRetract e₀ e₁ π p := by
  let : HasLiftingProperty (initial.to Y) p := hp _ inferInstance
  let sectionSquare : CommSq (initial.to X) (initial.to Y) p (𝟙 Y) :=
    ⟨initial.hom_ext _ _⟩
  let s := sectionSquare.lift
  have hs : s ≫ p = 𝟙 Y := sectionSquare.fac_right
  let homotopySquare : CommSq (coprod.desc (𝟙 X) (p ≫ s))
      (coprod.desc (e₀.app X) (e₁.app X)) p (π.app X ≫ p) :=
    ⟨by
      apply coprod.hom_ext
      · simp only [coprod.inl_desc_assoc, Category.id_comp, reassoc_of% h₀]
      · simp only [coprod.inr_desc_assoc, Category.assoc, hs, Category.comp_id,
          reassoc_of% h₁]⟩
  have hLift : homotopySquare.HasLift := (hp _ hEndpoints).sq_hasLift homotopySquare
  refine ⟨s, homotopySquare.lift, hs, ?_, ?_, homotopySquare.fac_right⟩
  · simpa only [coprod.inl_desc_assoc, coprod.inl_desc] using
      (coprod.inl ≫= homotopySquare.fac_left)
  · simpa only [coprod.inr_desc_assoc, coprod.inr_desc] using
      (coprod.inr ≫= homotopySquare.fac_left)

/-- For a naive fibration, a dual strong deformation retract supplies lifts
against every monomorphism by filling the cylinder union at endpoint one
and reading its restriction to endpoint zero. -/
theorem IsDualStrongDeformationRetract.monomorphisms_rlp [HasPushouts C]
    {I : C ⥤ C} {e₀ e₁ : 𝟭 C ⟶ I} {π : I ⟶ 𝟭 C}
    {X Y : C} {p : X ⟶ Y} (hDeformation : IsDualStrongDeformationRetract e₀ e₁ π p)
    {An : MorphismProperty C} (hp : An.rlp p)
    (h₀ : ∀ L, e₀.app L ≫ π.app L = 𝟙 L) (h₁ : ∀ L, e₁.app L ≫ π.app L = 𝟙 L)
    (hAn : ∀ {K L : C} (i : K ⟶ L), Mono i → An (endpointPrismInclusion e₁ i)) :
    (monomorphisms C).rlp p := by
  obtain ⟨s, k, hs, hk₀, hk₁, hkπ⟩ := hDeformation
  intro K L i hi
  refine ⟨?_⟩
  intro a b sq
  have nat₁a : e₁.app K ≫ I.map a = a ≫ e₁.app X := (e₁.naturality a).symm
  have compatible : e₁.app K ≫ (I.map a ≫ k) = i ≫ (b ≫ s) := by
    rw [reassoc_of% nat₁a, hk₁, ← Category.assoc, sq.w]
    simp only [Category.assoc]
  let j := endpointPrismInclusion e₁ i
  let q := pushout.desc (I.map a ≫ k) (b ≫ s) compatible
  have natπa : I.map a ≫ π.app X = π.app K ≫ a := π.naturality a
  have natπi : I.map i ≫ π.app L = π.app K ≫ i := π.naturality i
  have w : q ≫ p = j ≫ (π.app L ≫ b) := by
    apply pushout.hom_ext
    · simp only [q, j, endpointPrismInclusion, pushout.inl_desc_assoc, Category.assoc,
        hkπ, reassoc_of% natπa, reassoc_of% natπi, sq.w]
    · simp only [q, j, endpointPrismInclusion, pushout.inr_desc_assoc, Category.assoc,
        hs, Category.comp_id, reassoc_of% (h₁ L)]
  let : HasLiftingProperty j p := hp _ (hAn i hi)
  let prismSquare : CommSq q j p (π.app L ≫ b) := ⟨w⟩
  refine ⟨⟨e₀.app L ≫ prismSquare.lift, ?_, ?_⟩⟩
  · have nat₀i : i ≫ e₀.app L = e₀.app K ≫ I.map i := e₀.naturality i
    have nat₀a : e₀.app K ≫ I.map a = a ≫ e₀.app X := (e₀.naturality a).symm
    have hCylinder : I.map i ≫ prismSquare.lift = I.map a ≫ k := by
      simpa only [j, q, endpointPrismInclusion, pushout.inl_desc_assoc, pushout.inl_desc]
        using (pushout.inl (e₁.app K) i ≫= prismSquare.fac_left)
    rw [reassoc_of% nat₀i, hCylinder, reassoc_of% nat₀a, hk₀, Category.comp_id]
  · rw [Category.assoc, prismSquare.fac_right, reassoc_of% (h₀ L)]

/-- Cisinski 2.4.27. A naive fibration is a trivial fibration exactly when it
is the dual of a strong deformation retract. -/
theorem monomorphisms_rlp_iff_isDualStrongDeformationRetract
    [HasInitial C] [InitialMonoClass C] [HasBinaryCoproducts C] [HasPushouts C]
    {I : C ⥤ C} (e₀ e₁ : 𝟭 C ⟶ I) (π : I ⟶ 𝟭 C)
    {X Y : C} {p : X ⟶ Y} {An : MorphismProperty C} (hp : An.rlp p)
    (h₀ : ∀ L, e₀.app L ≫ π.app L = 𝟙 L) (h₁ : ∀ L, e₁.app L ≫ π.app L = 𝟙 L)
    (hEndpoints : Mono (coprod.desc (e₀.app X) (e₁.app X)))
    (hAn : ∀ {K L : C} (i : K ⟶ L), Mono i → An (endpointPrismInclusion e₁ i)) :
    (monomorphisms C).rlp p ↔ IsDualStrongDeformationRetract e₀ e₁ π p :=
  ⟨fun h => isDualStrongDeformationRetract_of_monomorphisms_rlp e₀ e₁ π h (h₀ X) (h₁ X)
      hEndpoints,
    fun h => h.monomorphisms_rlp hp h₀ h₁ hAn⟩

end LeanFormalizations.PresheafCylinder
