module

import LeanFormalizations.InfinityCosmos.AdjunctionPrismNormalization

/-!
# Classification of ordinary pairs and the actual normalized subspace
-/

open CategoryTheory SimplicialCategory SSet MonoidalCategory
open CartesianMonoidalCategory (fst)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.AdjunctionPrismNormalizationTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Quasicategories TrianglePrism
open AdjunctionPrisms

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
  [Quasicategory (sHom Y Y)] [Quasicategory (sHom Y X)] {K L : SSet.{v}}

local notation "A" => SSet.yonedaEquiv.symm α.simplex
local notation "U" => space f g η ε α β
local notation "I" => inclusion f g η ε α β

theorem comparison : KanComplex U ∧ HasSimplicialHomotopyInverse I :=
  ⟨kan_space f g η ε α β, inclusion_equivalence f g η ε α β⟩

theorem normalized (D : Normalized.Prisms f g η ε α β K) :
    let w := Normalized.prismEquiv f g η ε α β K D
    Gamma.family A (gamma f g η ε α β (w ≫ I)) = fst _ K ≫ Gamma.chosen A ∧
    family f g η ε α β (w ≫ I) = D.val := by
  intro w
  obtain ⟨a, b⟩ := inclusion_diagrams f g η ε α β w
  refine ⟨a, b.trans ?_⟩
  obtain ⟨h₀, h₁, h₂⟩ := Normalized.assemble_cells f g η ε α β w
  have hc := Normalized.prismEquiv_diagrams f g η ε α β D
  apply family_ext
  intro j
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  · exact h₀.trans ((Normalized.boundary_iff f g η ε α β D.val).mp D.property).1.symm
  · exact h₁.trans (congrArg Prod.fst hc)
  · exact h₂.trans (congrArg Prod.snd hc)

theorem actual_pair (x : K ⟶ Gamma.space A) (D : prism ⊗ K ⟶ sHom Y Y)
    (h : Boundary f g η ε α β x D) :
    ∃! z : K ⟶ U, Gamma.family A (gamma f g η ε α β z) = Gamma.family A x ∧
      family f g η ε α β z = D := by
  obtain ⟨z, a, b⟩ := AdjunctionPrisms.exists_family f g η ε α β x D h
  refine ⟨z, ⟨by rw [a], b⟩, ?_⟩
  rintro w ⟨c, d⟩
  apply family_extensionality f g η ε α β w z _ (d.trans b.symm)
  apply (Gamma.familyEquiv A K).injective
  apply Subtype.ext
  rw [Gamma.familyEquiv_val, Gamma.familyEquiv_val, a, c]

omit [Quasicategory (sHom Y X)] in
theorem reindex (z : K ⟶ U) (k : L ⟶ K) :
    gamma f g η ε α β (k ≫ z) = k ≫ gamma f g η ε α β z ∧
    family f g η ε α β (k ≫ z) = prism ◁ k ≫ family f g η ε α β z :=
  ⟨by simp only [gamma, Category.assoc], family_pre f g η ε α β z k⟩

end

end LeanFormalizations.AdjunctionPrismNormalizationTests
