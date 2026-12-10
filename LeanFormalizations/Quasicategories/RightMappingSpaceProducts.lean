module

public import LeanFormalizations.Quasicategories.RightMappingSpaces

/-!
# Right mapping simplicial sets of products

The right mapping simplicial set between paired vertices of a Cartesian
product is the product of the two right mapping simplicial sets. Under
the join correspondence its projections are the maps induced by the
ambient projections. This is the product comparison used in the
representable mapping-space arguments of Cnossen, *Stable Homotopy Theory
and Higher Algebra*, Definition 1.7.1 and §4.1.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The right mapping simplicial set of a product is the product of the two
mapping simplicial sets. -/
noncomputable def rightMappingSpaceProductIso (X Y : SSet.{u})
    (x₀ x₁ : X _⦋0⦌) (y₀ y₁ : Y _⦋0⦌) :
    rightMappingSpace (X := X ⊗ Y) (x₀, y₀) (x₁, y₁) ≅
      rightMappingSpace x₀ x₁ ⊗ rightMappingSpace y₀ y₁ := by
  let v₀ : (X ⊗ Y) _⦋0⦌ := (x₀, y₀)
  let v₁ : (X ⊗ Y) _⦋0⦌ := (x₁, y₁)
  let VX := rightMappingSpace x₀ x₁
  let VY := rightMappingSpace y₀ y₁
  let V := rightMappingSpace (X := X ⊗ Y) v₀ v₁
  let M := VX ⊗ VY
  let toX : V ⟶ VX := rightMappingSpaceMap (fst X Y) v₀ v₁
  let toY : V ⟶ VY := rightMappingSpaceMap (snd X Y) v₀ v₁
  let forward : V ⟶ M := lift toX toY
  let xMap := rightMappingSpaceHomEquiv M x₀ x₁ (fst VX VY)
  let yMap := rightMappingSpaceHomEquiv M y₀ y₁ (snd VX VY)
  let e := rightMappingSpaceHomEquiv M (X := X ⊗ Y) v₀ v₁
  let backward : M ⟶ V := e.symm ⟨lift xMap.val yMap.val, by
    constructor
    · apply CartesianMonoidalCategory.hom_ext
      · simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
          using! xMap.property.1
      · simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.const_comp]
          using! yMap.property.1
    · apply CartesianMonoidalCategory.hom_ext
      · simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
          using! xMap.property.2
      · simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.const_comp]
          using! yMap.property.2⟩
  have hfrom : (e backward).val = lift xMap.val yMap.val := by
    dsimp [backward]
    rw [Equiv.apply_symm_apply]
  have htoX : forward ≫ fst VX VY = toX := CartesianMonoidalCategory.lift_fst _ _
  have htoY : forward ≫ snd VX VY = toY := CartesianMonoidalCategory.lift_snd _ _
  refine ⟨forward, backward, ?_, ?_⟩
  · apply (rightMappingSpaceHomEquiv V (X := X ⊗ Y) v₀ v₁).injective
    apply Subtype.ext
    refine (rightMappingSpaceHomEquiv_naturality v₀ v₁ forward backward).trans ?_
    change _ ≫ (e backward).val = _
    rw [hfrom]
    apply CartesianMonoidalCategory.hom_ext
    · have h := rightMappingSpaceHomEquiv_naturality x₀ x₁ forward (fst VX VY)
      rw [htoX] at h
      have hmap := rightMappingSpaceMap_homEquiv (fst X Y) v₀ v₁ (𝟙 V)
      rw [Category.id_comp] at hmap
      simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst] using! h.symm.trans hmap
    · have h := rightMappingSpaceHomEquiv_naturality y₀ y₁ forward (snd VX VY)
      rw [htoY] at h
      have hmap := rightMappingSpaceMap_homEquiv (snd X Y) v₀ v₁ (𝟙 V)
      rw [Category.id_comp] at hmap
      simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd] using! h.symm.trans hmap
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, htoX, Category.id_comp]
      apply (rightMappingSpaceHomEquiv M x₀ x₁).injective
      apply Subtype.ext
      calc
        _ = (e backward).val ≫ fst X Y :=
          rightMappingSpaceMap_homEquiv (fst X Y) v₀ v₁ backward
        _ = _ := by rw [hfrom, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, htoY, Category.id_comp]
      apply (rightMappingSpaceHomEquiv M y₀ y₁).injective
      apply Subtype.ext
      calc
        _ = (e backward).val ≫ snd X Y :=
          rightMappingSpaceMap_homEquiv (snd X Y) v₀ v₁ backward
        _ = _ := by rw [hfrom, CartesianMonoidalCategory.lift_snd]

/-- The first component of the mapping-space product comparison is the map of the
first ambient projection. -/
theorem rightMappingSpaceProductIso_hom_fst (X Y : SSet.{u})
    (x₀ x₁ : X _⦋0⦌) (y₀ y₁ : Y _⦋0⦌) :
    (rightMappingSpaceProductIso X Y x₀ x₁ y₀ y₁).hom ≫
      fst (rightMappingSpace x₀ x₁) (rightMappingSpace y₀ y₁) =
        rightMappingSpaceMap (fst X Y) (x₀, y₀) (x₁, y₁) :=
  CartesianMonoidalCategory.lift_fst _ _

/-- The second component of the mapping-space product comparison is the map of the
second ambient projection. -/
theorem rightMappingSpaceProductIso_hom_snd (X Y : SSet.{u})
    (x₀ x₁ : X _⦋0⦌) (y₀ y₁ : Y _⦋0⦌) :
    (rightMappingSpaceProductIso X Y x₀ x₁ y₀ y₁).hom ≫
      snd (rightMappingSpace x₀ x₁) (rightMappingSpace y₀ y₁) =
        rightMappingSpaceMap (snd X Y) (x₀, y₀) (x₁, y₁) :=
  CartesianMonoidalCategory.lift_snd _ _

end LeanFormalizations.Quasicategories
