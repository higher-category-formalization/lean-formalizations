module

public import LeanFormalizations.Quasicategories.TrianglePrismGluing
public import LeanFormalizations.InfinityCosmos.ImageAdjunctionTetrahedra

/-!
# The normalized δ prism of an adjunction

In [A2 §3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#3-comparing-the-next-path)
fix the indicated γ and the double degeneracy on the first tetrahedron
of δ. We describe the resulting δ by its exterior triangles and that
first tetrahedron. The two remaining tetrahedra agree along 013 by
construction. That triangle can vary with the parameter.
-/

public section

open CategoryTheory SimplicialCategory SSet MonoidalCategory
open CartesianMonoidalCategory (fst whiskerRight_fst_assoc)
open scoped Simplicial

universe v u w

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Normalized

open HomotopyTwoCategory Quasicategories TrianglePrism SimplicialSquareGluing

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)

local notation "Q" => sHom Y Y
local notation "O" => omega f g η ε α
local notation "T" => tau f g η ε β
local notation "e" => SSet.yonedaEquiv.symm ε.edge
local notation "s" => SSet.yonedaEquiv.symm (SimplicialObject.σ Q 0 ε.edge)

/-- The first three vertices coincide. -/
def firstCell : Δ[3] ⟶ Q := stdSimplex.σ 0 ≫ s

theorem firstCell_faces :
    stdSimplex.δ 0 ≫ firstCell f g ε = s ∧
    stdSimplex.δ 1 ≫ firstCell f g ε = s ∧
    stdSimplex.δ 2 ≫ firstCell f g ε = s ∧
    stdSimplex.δ 3 ≫ firstCell f g ε =
      stdSimplex.σ 0 ≫ stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e := by
  have hs : s = stdSimplex.σ 0 ≫ e := (stdSimplex.σ_comp_yonedaEquiv_symm ..).symm
  rw [firstCell, hs]
  simp only [← Category.assoc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact congrArg (· ≫ e) (by decide)

variable {K : SSet.{v}}

/-- Fix the double degeneracy and the eight exterior triangles. Both
halves of each side square are imposed in geometric coordinates.
The short sides 01 and 12 come from the chosen α and the counit square.
The long side 02 is the minimum square on ε. -/
def Boundary (D : prism ⊗ K ⟶ Q) : Prop :=
  cell 0 ▷ K ≫ D = fst _ K ≫ firstCell f g ε ∧
  SSet.ι₀ ▷ K ≫ D = fst _ K ≫ horn₃₂.ι₃ ≫ (T).diagram ∧
  SSet.ι₁ ▷ K ≫ D = fst _ K ≫ s ∧
  (triangle01 ≫ stdSimplex.δ 2 ▷ Δ[1]) ▷ K ≫ D =
    fst _ K ≫ stdSimplex.σ 0 ≫ stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e ∧
  (triangle10 ≫ stdSimplex.δ 2 ▷ Δ[1]) ▷ K ≫ D = fst _ K ≫ horn₃₂.ι₃ ≫ (O).diagram ∧
  (triangle01 ≫ stdSimplex.δ 0 ▷ Δ[1]) ▷ K ≫ D = fst _ K ≫ horn₃₂.ι₀ ≫ (O).diagram ∧
  (triangle10 ≫ stdSimplex.δ 0 ▷ Δ[1]) ▷ K ≫ D = fst _ K ≫ horn₃₂.ι₀ ≫ (T).diagram ∧
  (triangle01 ≫ stdSimplex.δ 1 ▷ Δ[1]) ▷ K ≫ D = fst _ K ≫ s ∧
  (triangle10 ≫ stdSimplex.δ 1 ▷ Δ[1]) ▷ K ≫ D = fst _ K ≫ s

/-- The exterior conditions are exactly the two prescribed horns after
fixing the first tetrahedron. The 023 face of the middle cell is forced
by its overlap with the first. -/
theorem boundary_iff (D : prism ⊗ K ⟶ Q) :
    Boundary f g η ε α β D ↔
    cell 0 ▷ K ≫ D = fst _ K ≫ firstCell f g ε ∧
    (horn 3 2).ι ▷ K ≫ cell 1 ▷ K ≫ D = fst _ K ≫ (O).diagram ∧
    (horn 3 2).ι ▷ K ≫ cell 2 ▷ K ≫ D = fst _ K ≫ (T).diagram := by
  obtain ⟨d₀, d₁, d₂, d₃⟩ := firstCell_faces f g ε
  rw [Boundary, horn_iff, horn_iff, (omega_faces f g η ε α).2.2, (tau_faces f g η ε β).2.2,
    ← TrianglePrism.bottom, ← TrianglePrism.top, ← side01.1, ← side01.2,
    ← side12.1, ← side12.2, ← side02.1, ← side02.2]
  simp only [comp_whiskerRight, Category.assoc]
  refine and_congr_right fun h ↦ ?_
  have hh : stdSimplex.δ 1 ▷ K ≫ cell 1 ▷ K ≫ D = fst _ K ≫ s := by
    rw [← comp_whiskerRight_assoc, ← first_overlap, comp_whiskerRight_assoc,
      h, whiskerRight_fst_assoc, d₁]
  rw [h, whiskerRight_fst_assoc, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
    d₀, d₂, d₃, hh]
  tauto

/-- All normalized δ diagrams with simplicial parameter K. -/
abbrev Prisms (K : SSet.{v}) :=
  {D : prism ⊗ K ⟶ Q // Boundary f g η ε α β D}

/-- The two restrictions agree on their entire common face. -/
def restrict (D : Prisms f g η ε α β K) : JointTetrahedron.diagrams O T K := by
  obtain ⟨_, ho, ht⟩ := (boundary_iff f g η ε α β _).mp D.property
  refine ⟨(cell 1 ▷ K ≫ D.val, cell 2 ▷ K ≫ D.val), ho, ht, ?_⟩
  rw [← comp_whiskerRight_assoc, second_overlap, comp_whiskerRight_assoc]

theorem restrict_bijective :
    Function.Bijective (restrict f g η ε α β (K := K)) := by
  constructor
  · intro D E h
    apply Subtype.ext
    apply family_ext
    intro j
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
    · exact D.property.1.trans E.property.1.symm
    · exact congrArg (fun z ↦ z.val.1) h
    · exact congrArg (fun z ↦ z.val.2) h
  · rintro ⟨⟨a, b⟩, ha, hb, hab⟩
    have first : stdSimplex.δ 1 ▷ K ≫ fst _ K ≫ firstCell f g ε = stdSimplex.δ 1 ▷ K ≫ a := by
      have h := ((horn_iff (O).diagram a).mp ha).2.2
      rw [whiskerRight_fst_assoc, (firstCell_faces f g ε).2.1, h,
        (omega_faces f g η ε α).2.2]
    obtain ⟨D, h₀, h₁, h₂⟩ := glue_family _ a b first hab
    have hd : Boundary f g η ε α β D := by
      rw [boundary_iff, h₁, h₂]
      exact ⟨h₀, ha, hb⟩
    exact ⟨⟨D, hd⟩, Subtype.ext (Prod.ext h₁ h₂)⟩

variable [Quasicategory (sHom Y Y)]

/-- Normalized δ prisms with parameter K classify maps from K into the
joint space. Both prescribed triangles stay fixed, while μ can vary. -/
def prismEquiv (K : SSet.{v}) :
    Prisms f g η ε α β K ≃ (K ⟶ tetrahedra f g η ε α β) :=
  (Equiv.ofBijective _ (restrict_bijective f g η ε α β)).trans
    (tetrahedraEquiv f g η ε α β K).symm

theorem prismEquiv_diagrams (D : Prisms f g η ε α β K) :
    (tetrahedraEquiv f g η ε α β K (prismEquiv f g η ε α β K D)).val =
      (cell 1 ▷ K ≫ D.val, cell 2 ▷ K ≫ D.val) := by
  rw [prismEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The prism obtained from a joint family. -/
def assemble (a : K ⟶ tetrahedra f g η ε α β) : prism ⊗ K ⟶ Q :=
  ((prismEquiv f g η ε α β K).symm a).val

theorem assemble_boundary (a : K ⟶ tetrahedra f g η ε α β) :
    Boundary f g η ε α β (assemble f g η ε α β a) :=
  ((prismEquiv f g η ε α β K).symm a).property

theorem assemble_cells (a : K ⟶ tetrahedra f g η ε α β) :
    cell 0 ▷ K ≫ assemble f g η ε α β a = fst _ K ≫ firstCell f g ε ∧
    cell 1 ▷ K ≫ assemble f g η ε α β a = (tetrahedraEquiv f g η ε α β K a).val.1 ∧
    cell 2 ▷ K ≫ assemble f g η ε α β a = (tetrahedraEquiv f g η ε α β K a).val.2 := by
  have h := prismEquiv_diagrams f g η ε α β ((prismEquiv f g η ε α β K).symm a)
  rw [Equiv.apply_symm_apply] at h
  exact ⟨(assemble_boundary f g η ε α β a).1, congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩

theorem assemble_pre {L : SSet.{v}} (a : K ⟶ tetrahedra f g η ε α β) (k : L ⟶ K) :
    assemble f g η ε α β (k ≫ a) = prism ◁ k ≫ assemble f g η ε α β a := by
  obtain ⟨h₀, h₁, h₂⟩ := assemble_cells f g η ε α β a
  obtain ⟨d₀, d₁, d₂⟩ := assemble_cells f g η ε α β (k ≫ a)
  apply family_ext
  intro j
  rw [← whisker_exchange_assoc]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  · rw [d₀, h₀, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · rw [d₁, h₁, tetrahedraEquiv_pre]
  · rw [d₂, h₂, tetrahedraEquiv_pre]

variable {B : Type w} [Category.{v} B] [SimplicialCategory B]
  (F : EnrichedFunctor SSet.{v} C B)
  [Quasicategory (sHom (F.obj Y) (F.obj Y))]

/-- On the actual image data, both procedures give the very same prism. -/
theorem assemble_image (a : K ⟶ tetrahedra f g η ε α β) :
    assemble (imageArrow F f) (imageArrow F g) (imageUnit f g η F) (imageCounit f g ε F)
      (imageRight f g η ε α F) (imageLeft f g η ε β F)
      (a ≫ imageTetrahedraMap f g η ε α β F) =
        assemble f g η ε α β a ≫ F.map Y Y := by
  obtain ⟨h₀, h₁, h₂⟩ := assemble_cells f g η ε α β a
  obtain ⟨d₀, d₁, d₂⟩ := assemble_cells _ _ _ _ _ _ (a ≫ imageTetrahedraMap f g η ε α β F)
  apply family_ext
  intro j
  rw [← Category.assoc]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  · rw [d₀, h₀, firstCell, firstCell, Category.assoc, Category.assoc,
      SSet.yonedaEquiv_symm_comp, σ_naturality_apply, imageCounit_edge]
  · rw [d₁, h₁, imageTetrahedraMap_diagrams]
  · rw [d₂, h₂, imageTetrahedraMap_diagrams]

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Normalized
