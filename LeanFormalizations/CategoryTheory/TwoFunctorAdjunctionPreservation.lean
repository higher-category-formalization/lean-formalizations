module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Preservation of adjunctions, equivalences, and mates by 2-functors

Riehl–Verity, Elements of ∞-Category Theory, Exercise B.3.iv.
The square comparison includes the canonical boundary transports. We prove the
pseudofunctor form first, then specialize to strict 2-functors.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

namespace LeanFormalizations.CategoryTheory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Literal raw inverse-equivalence data are sent to raw inverse-equivalence
data, without requiring triangle identities or changing either supplied cell. -/
def mapRawInverseEquivalenceData (F : Pseudofunctor B C) {a b : B}
    {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) :
    (𝟙 (F.obj a) ≅ F.map f ≫ F.map g) ×
      (F.map g ≫ F.map f ≅ 𝟙 (F.obj b)) :=
  ⟨(F.mapId a).symm ≪≫ F.map₂Iso η ≪≫ F.mapComp f g,
    (F.mapComp g f).symm ≪≫ F.map₂Iso ε ≪≫ F.mapId b⟩

/-- The original inverse-equivalence cells transported by a pseudofunctor.
The selected hom, inverse, unit and counit are preserved with the indicated
canonical boundary isomorphisms, rather than replaced by new choices. -/
def mapSpecifiedEquivalence (F : Pseudofunctor B C) {a b : B}
    (e : Bicategory.Equivalence a b) :
    Bicategory.Equivalence (F.obj a) (F.obj b) where
  hom := F.map e.hom
  inv := F.map e.inv
  unit := (F.mapId a).symm ≪≫ F.map₂Iso e.unit ≪≫ F.mapComp e.hom e.inv
  counit := (F.mapComp e.inv e.hom).symm ≪≫ F.map₂Iso e.counit ≪≫ F.mapId b
  left_triangle := by
    apply Iso.ext
    change leftZigzag (F.mapAdjunction e.adj).unit (F.mapAdjunction e.adj).counit =
      (λ_ (F.map e.hom)).hom ≫ (ρ_ (F.map e.hom)).inv
    exact (F.mapAdjunction e.adj).left_triangle

/-- The two literal unit/counit images of a specified adjunction under a
strict 2-functor, with the only casts coming from its strict laws. -/
theorem strictMapAdjunctionCells (F : StrictPseudofunctor B C) {a b : B}
    {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r) :
    (F.mapAdjunction adj).unit =
        eqToHom (F.map_id a).symm ≫ F.map₂ adj.unit ≫ eqToHom (F.map_comp l r) ∧
      (F.mapAdjunction adj).counit =
        eqToHom (F.map_comp r l).symm ≫ F.map₂ adj.counit ≫ eqToHom (F.map_id b) :=
  ⟨F.mapAdjunction_unit' adj, F.mapAdjunction_counit' adj⟩

private theorem mapAssocInv (F : Pseudofunctor B C)
    {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map₂ (α_ f g h).inv =
      (F.mapComp f (g ≫ h)).hom ≫
        F.map f ◁ (F.mapComp g h).hom ≫
        (α_ (F.map f) (F.map g) (F.map h)).inv ≫
        (F.mapComp f g).inv ▷ F.map h ≫
        (F.mapComp (f ≫ g) h).inv := by
  rw [F.map₂_iso_inv]
  apply IsIso.inv_eq_of_hom_inv_id
  simp [Category.assoc]

private theorem mapRightUnitorInv (F : Pseudofunctor B C)
    {a b : B} (f : a ⟶ b) :
    F.map₂ (ρ_ f).inv =
      (ρ_ (F.map f)).inv ≫ F.map f ◁ (F.mapId b).inv ≫
        (F.mapComp f (𝟙 b)).inv := by
  rw [F.map₂_iso_inv]
  apply IsIso.inv_eq_of_hom_inv_id
  simp [Category.assoc]

private theorem mapHomEquiv₂ (F : Pseudofunctor B C)
    {a b c : B} {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r)
    {g : a ⟶ b} {h : a ⟶ c} (σ : g ≫ l ⟶ h) :
    (F.mapAdjunction adj).homEquiv₂
        ((F.mapComp g l).inv ≫ F.map₂ σ) =
      F.map₂ (adj.homEquiv₂ σ) ≫ (F.mapComp h r).hom := by
  simp [Adjunction.homEquiv₂_apply, mapAssocInv, mapRightUnitorInv, Category.assoc]

private theorem mapHomEquiv₁ (F : Pseudofunctor B C)
    {a b c : B} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r)
    {g : a ⟶ c} {h : b ⟶ c} (σ : g ⟶ l ≫ h) :
    (F.mapAdjunction adj).homEquiv₁
        (F.map₂ σ ≫ (F.mapComp l h).hom) =
      (F.mapComp r g).inv ≫ F.map₂ (adj.homEquiv₁ σ) := by
  simp [Adjunction.homEquiv₁_apply, mapAssocInv, Category.assoc]

private theorem homEquiv₂_postcomp {a b c : B} {l : b ⟶ c} {r : c ⟶ b}
    (adj : l ⊣ r) {g : a ⟶ b} {h h' : a ⟶ c}
    (σ : g ≫ l ⟶ h) (θ : h ⟶ h') :
    adj.homEquiv₂ (σ ≫ θ) = adj.homEquiv₂ σ ≫ θ ▷ r := by
  simp [Adjunction.homEquiv₂_apply, Category.assoc]

private theorem homEquiv₁_postcomp {a b c : B} {l : a ⟶ b} {r : b ⟶ a}
    (adj : l ⊣ r) {g : a ⟶ c} {h h' : b ⟶ c}
    (σ : g ⟶ l ≫ h) (θ : h ⟶ h') :
    adj.homEquiv₁ (σ ≫ l ◁ θ) = adj.homEquiv₁ σ ≫ θ := by
  simp only [Adjunction.homEquiv₁_apply, whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    leftUnitor_naturality]

private theorem mate_expansion {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a}
    {l₂ : c ⟶ d} {r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    {g : a ⟶ c} {h : b ⟶ d} (σ : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv adj₁ adj₂ σ =
      adj₁.homEquiv₁ (adj₂.homEquiv₂ σ ≫ (α_ l₁ h r₂).hom) := by
  simp [mateEquiv]

/-- An actual mate pair remains a mate pair after applying a pseudofunctor.
The two sides are the images of the specified input square and its actual
mate, with all four boundary comparison isomorphisms shown. -/
theorem mapSpecifiedMate (F : Pseudofunctor B C)
    {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a}
    {l₂ : c ⟶ d} {r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    {g : a ⟶ c} {h : b ⟶ d} (σ : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₂)
        ((F.mapComp g l₂).inv ≫ F.map₂ σ ≫ (F.mapComp l₁ h).hom) =
      (F.mapComp r₁ g).inv ≫ F.map₂ (mateEquiv adj₁ adj₂ σ) ≫
        (F.mapComp h r₂).hom := by
  simp only [mate_expansion]
  have hc :
      (F.mapAdjunction adj₂).homEquiv₂
          ((F.mapComp g l₂).inv ≫ F.map₂ σ ≫ (F.mapComp l₁ h).hom) ≫
          (α_ (F.map l₁) (F.map h) (F.map r₂)).hom =
        (F.map₂ (adj₂.homEquiv₂ σ ≫ (α_ l₁ h r₂).hom) ≫
          (F.mapComp l₁ (h ≫ r₂)).hom) ≫
          F.map l₁ ◁ (F.mapComp h r₂).hom := by
    calc
      _ = ((F.map₂ (adj₂.homEquiv₂ σ) ≫ (F.mapComp (l₁ ≫ h) r₂).hom) ≫
          (F.mapComp l₁ h).hom ▷ F.map r₂) ≫
          (α_ (F.map l₁) (F.map h) (F.map r₂)).hom := by
        rw [← Category.assoc ((F.mapComp g l₂).inv) (F.map₂ σ)
          ((F.mapComp l₁ h).hom), homEquiv₂_postcomp, mapHomEquiv₂]
      _ = _ := by simp [Category.assoc]
  rw [hc, homEquiv₁_postcomp, mapHomEquiv₁]
  exact Category.assoc _ _ _

/-- The same actual comparison for the strict functors of Exercise B.3.iv,
using only their equalities of composites as boundary transports. -/
theorem strictMapSpecifiedMate (F : StrictPseudofunctor B C)
    {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a}
    {l₂ : c ⟶ d} {r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    {g : a ⟶ c} {h : b ⟶ d} (σ : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₂)
        (eqToHom (F.map_comp g l₂).symm ≫ F.map₂ σ ≫ eqToHom (F.map_comp l₁ h)) =
      eqToHom (F.map_comp r₁ g).symm ≫ F.map₂ (mateEquiv adj₁ adj₂ σ) ≫
        eqToHom (F.map_comp h r₂) := by
  simpa [StrictPseudofunctor.mapAdjunction, F.mapComp_eq_eqToIso] using
    mapSpecifiedMate F.toPseudofunctor adj₁ adj₂ σ

end LeanFormalizations.CategoryTheory

end
