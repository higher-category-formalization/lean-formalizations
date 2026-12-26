module

import LeanFormalizations.InfinityCosmos.MiddleDeltaCell

/-!
# The middle cell on normalized prisms and its overlap with τ
-/

open CategoryTheory SimplicialCategory SSet MonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.MiddleDeltaCellTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Quasicategories TrianglePrism
open MiddleDeltaCell

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
  [Quasicategory (sHom Y Y)] [Quasicategory (sHom Y X)] {K : SSet.{v}}

local notation "O" => omega f g η ε α
local notation "T" => tau f g η ε β
local notation "J" => includeOmega f g η ε α
local notation "M" => missing f g η ε α

theorem comparison :
    HasSimplicialHomotopyInverse J ∧ J ≫ M = JointTetrahedron.missing O :=
  ⟨include_equivalence f g η ε α, include_missing f g η ε α⟩

omit [Quasicategory (sHom Y X)] in
theorem varying (z : K ⟶ space f g η ε α) (a : K ⟶ JointTetrahedron.extensions T) :
    stdSimplex.δ 2 ▷ K ≫ family f g η ε α z =
      stdSimplex.δ 2 ▷ K ≫ JointTetrahedron.family T a ↔
      z ≫ M = a ≫ JointTetrahedron.missing T :=
  same_face f g η ε α T z a

theorem normalized (D : Normalized.Prisms f g η ε α β K) :
    ∃ a : K ⟶ JointTetrahedron.extensions O, ∃ b : K ⟶ JointTetrahedron.extensions T,
      family f g η ε α (a ≫ J) = cell 1 ▷ K ≫ D.val ∧
      JointTetrahedron.family T b = cell 2 ▷ K ≫ D.val ∧
      (a ≫ J) ≫ M = b ≫ JointTetrahedron.missing T := by
  obtain ⟨_, h₁, h₂⟩ := (Normalized.boundary_iff f g η ε α β _).mp D.property
  obtain ⟨a, ha⟩ := JointTetrahedron.exists_family O _ h₁
  obtain ⟨b, hb⟩ := JointTetrahedron.exists_family T _ h₂
  refine ⟨a, b, (include_family f g η ε α a).trans ha, hb, ?_⟩
  apply (varying f g η ε α β _ _).mp
  rw [include_family, ha, hb, ← comp_whiskerRight_assoc,
    second_overlap, comp_whiskerRight_assoc]

end

end LeanFormalizations.MiddleDeltaCellTests
