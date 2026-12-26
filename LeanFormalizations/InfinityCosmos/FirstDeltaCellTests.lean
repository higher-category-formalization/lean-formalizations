module

import LeanFormalizations.InfinityCosmos.FirstDeltaCell

/-!
# Relative extension and the first cell of the normalized prism
-/

open CategoryTheory SimplicialCategory SSet MonoidalCategory
open CartesianMonoidalCategory (fst)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.FirstDeltaCellTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Quasicategories TrianglePrism
open FirstDeltaCell

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) [Quasicategory (sHom Y Y)]
  {K L : SSet.{v}}

local notation "A" => SSet.yonedaEquiv.symm α.simplex
local notation "P" => projection f g η ε α

theorem extend (i : L ⟶ K) [Mono i] (x : K ⟶ Gamma.space A)
    (D : Δ[3] ⊗ L ⟶ sHom Y Y) (h : Boundary f g η ε α (i ≫ x) D) :
    ∃ E : Δ[3] ⊗ K ⟶ sHom Y Y, Boundary f g η ε α x E ∧ Δ[3] ◁ i ≫ E = D := by
  obtain ⟨z, hz⟩ := (familyEquiv f g η ε α L).surjective ⟨(i ≫ x, D), h⟩
  have e := congrArg Subtype.val hz
  rw [familyEquiv_val] at e
  obtain ⟨a, b⟩ := Prod.mk.inj e
  let sq : CommSq z i P x := ⟨a⟩
  let := trivial_projection f g η ε α i (inferInstanceAs (Mono i))
  refine ⟨family f g η ε α sq.lift, ?_, ?_⟩
  · simpa only [sq.fac_right] using family_boundary f g η ε α sq.lift
  · rw [← family_natural, sq.fac_left, b]

variable [Quasicategory (sHom Y X)]

theorem choices :
    KanComplex (space f g η ε α) ∧ HasSimplicialHomotopyInverse (P ≫ Gamma.projection A) :=
  ⟨kan_space f g η ε α, contractible f g η ε α⟩

omit [Quasicategory (sHom Y Y)] in
theorem normalized (β : LeftFiller f g η ε) (D : Normalized.Prisms f g η ε α β K) :
    ∃! z : K ⟶ space f g η ε α, z ≫ P = Gamma.center A K ∧
      family f g η ε α z = cell 0 ▷ K ≫ D.val := by
  obtain ⟨a, b⟩ := center_spec f g η ε α K
  have h := ((Normalized.boundary_iff f g η ε α β _).mp D.property).1
  refine ⟨center f g η ε α K, ⟨a, b.trans h.symm⟩, ?_⟩
  rintro z ⟨hp, hd⟩
  apply (familyEquiv f g η ε α K).injective
  apply Subtype.ext
  rw [familyEquiv_val, familyEquiv_val, hp, hd, h, a, b]

end

end LeanFormalizations.FirstDeltaCellTests
