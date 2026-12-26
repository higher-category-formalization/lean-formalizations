module

public import LeanFormalizations.InfinityCosmos.MiddleDeltaCell
import all LeanFormalizations.InfinityCosmos.MiddleDeltaCell
import all LeanFormalizations.InfinityCosmos.FirstDeltaCell
import all LeanFormalizations.InfinityCosmos.AdjunctionGammaPrism
import all LeanFormalizations.InfinityCosmos.JointTetrahedronFamilies

/-!
# Normalization of the two adjunction prisms

At fixed unit, counit and triangle representatives, compare both prisms
of [A2 §3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#3-comparing-the-next-path)
with the joint tetrahedra. No existence of a common face is assumed.
-/

public section

open CategoryTheory SimplicialCategory SSet Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst whiskerRight_fst_assoc)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.AdjunctionPrisms

open HomotopyTwoCategory Quasicategories TrianglePrism SimplicialSquareGluing
open PrescribedTriangle JointTetrahedron

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
  [Quasicategory (sHom Y Y)]

local notation "A" => SSet.yonedaEquiv.symm α.simplex
local notation "G" => Gamma.space A
local notation "Q" => sHom Y Y
local notation "F" => eHomWhiskerLeft SSet Y (f : X ⟶ Y)
local notation "O" => omega f g η ε α
local notation "T" => tau f g η ε β
local notation "R" => rim (doubleWhisker f g η) (counitDiagonal f g ε) ε
local notation "M" => MiddleDeltaCell.missing f g η ε α
local notation "s" => SSet.yonedaEquiv.symm (SimplicialObject.σ Q 0 ε.edge)
local notation "J" => MiddleDeltaCell.includeOmega f g η ε α

/-- The last two cells agree on 013. The base of the middle cell includes
γ and the first cell, with the diagonal of their common square free. -/
abbrev space := Limits.pullback (missing T) M

abbrev lastCell := pullback.fst (missing T) M
abbrev middleCell := pullback.snd (missing T) M

local notation "U" => space f g η ε α β
local notation "m" => middleCell f g η ε α β
local notation "t" => lastCell f g η ε α β
local notation "p" => MiddleDeltaCell.projection f g η ε α
local notation "q" => FirstDeltaCell.projection f g η ε α

theorem kan_space [Quasicategory (sHom Y X)] : KanComplex U := by
  let := MiddleDeltaCell.kan_space f g η ε α
  let := fibration_missing T
  let := kanFibration_pullback_snd (missing T) M
  exact HomotopicalAlgebra.isFibrant_of_fibration m

section Inclusion
variable [Quasicategory (sHom Y X)]

/-- Include the prescribed choices, keeping both tetrahedra. -/
def inclusion : tetrahedra f g η ε α β ⟶ U :=
  pullback.lift (second O T) (first O T ≫ J) (by
    rw [Category.assoc, MiddleDeltaCell.include_missing, first, second, pullback.condition])

local notation "I" => inclusion f g η ε α β

theorem inclusion_last : I ≫ t = second O T := pullback.lift_fst ..

theorem inclusion_middle : I ≫ m = first O T ≫ J := pullback.lift_snd ..

private theorem id_inverse (Z : SSet.{v}) : HasSimplicialHomotopyInverse (𝟙 Z) :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (MorphismProperty.rlp_of_isIso _ _)

/-- Normalizing γ and the first cell retains the homotopy type of the
entire space. Only the τ leg needs to be a fibration. -/
theorem inclusion_equivalence : HasSimplicialHomotopyInverse I := by
  let := kan_extensions O
  let := kan_extensions T
  let := kan_middle R
  let := kan_joint O T
  let := kan_joint T O
  let := MiddleDeltaCell.kan_space f g η ε α
  let := kan_space f g η ε α β
  let := fibration_missing T
  have h := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    («p» := missing T) («t» := missing O) (p' := missing T) (t' := M)
    J (𝟙 _) (𝟙 _) (by rw [MiddleDeltaCell.include_missing, Category.comp_id])
    (by rw [Category.id_comp, Category.comp_id])
    (MiddleDeltaCell.include_equivalence f g η ε α) (id_inverse _) (id_inverse _)
  refine hasSimplicialHomotopyInverse_of_iso_square _ I
    (pullbackSymmetry (missing T) (missing O)).hom (𝟙 _) ?_ h
  rw [Category.comp_id]
  apply pullback.hom_ext
  · rw [Category.assoc, inclusion_last, second, pullbackSymmetry_hom_comp_snd]
    simp
  · rw [Category.assoc, inclusion_middle, first, pullbackSymmetry_hom_comp_fst_assoc]
    simp

end Inclusion

variable {K L : SSet.{v}}

/-- Both ends and all three squares of δ. In particular the 01 square
is the image of the actual free side of the parameterized γ. -/
def Boundary (x : K ⟶ G) (D : prism ⊗ K ⟶ Q) : Prop :=
  SSet.ι₀ ▷ K ≫ D = fst _ K ≫ horn₃₂.ι₃ ≫ (T).diagram ∧
  SSet.ι₁ ▷ K ≫ D = fst _ K ≫ s ∧
  (stdSimplex.δ 2 ▷ Δ[1]) ▷ K ≫ D =
    (stdSimplex.δ 1 ▷ Δ[1]) ▷ K ≫ Gamma.family A x ≫ F ∧
  (triangle01 ≫ stdSimplex.δ 0 ▷ Δ[1]) ▷ K ≫ D = fst _ K ≫ horn₃₂.ι₀ ≫ (O).diagram ∧
  (triangle10 ≫ stdSimplex.δ 0 ▷ Δ[1]) ▷ K ≫ D = fst _ K ≫ horn₃₂.ι₀ ≫ (T).diagram ∧
  (triangle01 ≫ stdSimplex.δ 1 ▷ Δ[1]) ▷ K ≫ D = fst _ K ≫ s ∧
  (triangle10 ≫ stdSimplex.δ 1 ▷ Δ[1]) ▷ K ≫ D = fst _ K ≫ s

private theorem square_iff {Z : SSet.{v}} (a b : (Δ[1] ⊗ Δ[1]) ⊗ K ⟶ Z) :
    a = b ↔ triangle01 ▷ K ≫ a = triangle01 ▷ K ≫ b ∧
      triangle10 ▷ K ≫ a = triangle10 ▷ K ≫ b := by
  refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨u, v⟩
  apply transpose.injective
  apply SimplicialSquareGluing.isPushout.hom_ext
  · rw [← transpose_pre, ← transpose_pre, v]
  · rw [← transpose_pre, ← transpose_pre, u]

omit [Quasicategory (sHom Y Y)] in
theorem boundary_iff (x : K ⟶ G) (D : prism ⊗ K ⟶ Q) :
    Boundary f g η ε α β x D ↔
    FirstDeltaCell.Boundary f g η ε α x (cell 0 ▷ K ≫ D) ∧
    stdSimplex.δ 0 ▷ K ≫ cell 1 ▷ K ≫ D = fst _ K ≫ horn₃₂.ι₀ ≫ (O).diagram ∧
    stdSimplex.δ 3 ▷ K ≫ cell 1 ▷ K ≫ D =
      (triangle10 ≫ stdSimplex.δ 1 ▷ Δ[1]) ▷ K ≫ Gamma.family A x ≫ F ∧
    (horn 3 2).ι ▷ K ≫ cell 2 ▷ K ≫ D = fst _ K ≫ (T).diagram := by
  rw [Boundary, square_iff, FirstDeltaCell.Boundary, FirstDeltaCell.face,
    FirstDeltaCell.corner, horn_iff, (tau_faces f g η ε β).2.2, ← TrianglePrism.bottom,
    ← TrianglePrism.top, ← side12.1, ← side12.2, ← side02.1, ← side02.2,
    ← comp_whiskerRight_assoc triangle01, ← comp_whiskerRight_assoc triangle10,
    ← side01.1, ← side01.2]
  simp only [comp_whiskerRight, Category.assoc]
  constructor
  · rintro ⟨a, b, ⟨c, d⟩, e, h, i, j⟩
    rw [← comp_whiskerRight_assoc triangle01, ← side02.1, comp_whiskerRight_assoc] at c
    rw [← comp_whiskerRight_assoc triangle10, ← side02.2, comp_whiskerRight_assoc] at d
    exact ⟨⟨b, i, c⟩, e, d, a, h, j⟩
  · rintro ⟨⟨b, i, c⟩, e, d, a, h, j⟩
    rw [← comp_whiskerRight_assoc triangle01, ← side02.1, comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc triangle10, ← side02.2, comp_whiskerRight_assoc]
    exact ⟨a, b, ⟨c, d⟩, e, h, i, j⟩

/-- External diagrams. The frame imposed by Gamma.space fixes only the
ends and short sides of γ. No tetrahedron is prescribed separately. -/
abbrev Diagrams (K : SSet.{v}) :=
  {d : (K ⟶ G) × (prism ⊗ K ⟶ Q) // Boundary f g η ε α β d.1 d.2}

abbrev gamma (z : K ⟶ U) := (z ≫ m) ≫ p ≫ q

private theorem glue (z : K ⟶ U) :
    ∃ D : prism ⊗ K ⟶ Q,
      cell 0 ▷ K ≫ D = FirstDeltaCell.family f g η ε α ((z ≫ m) ≫ p) ∧
      cell 1 ▷ K ≫ D = MiddleDeltaCell.family f g η ε α (z ≫ m) ∧
      cell 2 ▷ K ≫ D = JointTetrahedron.family T (z ≫ t) := by
  apply glue_family
  · exact (MiddleDeltaCell.family_boundary f g η ε α (z ≫ m)).2.1.symm
  · apply (MiddleDeltaCell.same_face f g η ε α T _ _).mpr
    rw [Category.assoc, Category.assoc, middleCell, lastCell, pullback.condition]

/-- The actual δ prism with parameter K. -/
def family (z : K ⟶ U) := (glue f g η ε α β z).choose

theorem cells (z : K ⟶ U) :
    cell 0 ▷ K ≫ family f g η ε α β z = FirstDeltaCell.family f g η ε α ((z ≫ m) ≫ p) ∧
    cell 1 ▷ K ≫ family f g η ε α β z = MiddleDeltaCell.family f g η ε α (z ≫ m) ∧
    cell 2 ▷ K ≫ family f g η ε α β z = JointTetrahedron.family T (z ≫ t) :=
  (glue f g η ε α β z).choose_spec

theorem family_boundary (z : K ⟶ U) :
    Boundary f g η ε α β (gamma f g η ε α β z) (family f g η ε α β z) := by
  obtain ⟨a, b, c⟩ := cells f g η ε α β z
  obtain ⟨h, _, l⟩ := MiddleDeltaCell.family_boundary f g η ε α (z ≫ m)
  rw [boundary_iff, a, b, c, gamma, ← Category.assoc (z ≫ m)]
  exact ⟨FirstDeltaCell.family_boundary f g η ε α _, h, l, family_horn T _⟩

theorem family_pre (z : K ⟶ U) (u : L ⟶ K) :
    family f g η ε α β (u ≫ z) = prism ◁ u ≫ family f g η ε α β z := by
  obtain ⟨a, b, c⟩ := cells f g η ε α β z
  obtain ⟨a', b', c'⟩ := cells f g η ε α β (u ≫ z)
  apply family_ext
  intro j
  rw [← whisker_exchange_assoc]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  · rw [a, a', ← FirstDeltaCell.family_natural, Category.assoc u, Category.assoc u,
      Category.assoc z]
  · rw [b, b', ← MiddleDeltaCell.family_natural, Category.assoc u]
  · rw [c, c']
    simp only [JointTetrahedron.family, Category.assoc, uncurry_natural_left]

theorem family_extensionality (z w : K ⟶ U)
    (hx : gamma f g η ε α β z = gamma f g η ε α β w)
    (hd : family f g η ε α β z = family f g η ε α β w) : z = w := by
  obtain ⟨a, b, c⟩ := cells f g η ε α β z
  obtain ⟨a', b', c'⟩ := cells f g η ε α β w
  rw [hd, a'] at a
  rw [hd, b'] at b
  rw [hd, c'] at c
  apply pullback.hom_ext
  · exact family_injective T c.symm
  · change z ≫ m = w ≫ m
    apply (MiddleDeltaCell.familyEquiv f g η ε α K).injective
    apply Subtype.ext
    rw [MiddleDeltaCell.familyEquiv_val, MiddleDeltaCell.familyEquiv_val]
    refine Prod.ext ?_ b.symm
    apply (FirstDeltaCell.familyEquiv f g η ε α K).injective
    apply Subtype.ext
    rw [FirstDeltaCell.familyEquiv_val, FirstDeltaCell.familyEquiv_val]
    exact Prod.ext (by simpa only [gamma, Category.assoc] using hx) a.symm

theorem exists_family (x : K ⟶ G) (D : prism ⊗ K ⟶ Q) (hd : Boundary f g η ε α β x D) :
    ∃ z : K ⟶ U, gamma f g η ε α β z = x ∧ family f g η ε α β z = D := by
  obtain ⟨h₀, h₁, h₃, h₂⟩ := (boundary_iff f g η ε α β x D).mp hd
  obtain ⟨u, hu⟩ := (FirstDeltaCell.familyEquiv f g η ε α K).surjective
    ⟨(x, cell 0 ▷ K ≫ D), h₀⟩
  have e := congrArg Subtype.val hu
  rw [FirstDeltaCell.familyEquiv_val] at e
  obtain ⟨ux, ud⟩ := Prod.mk.inj e
  have hm : MiddleDeltaCell.Boundary f g η ε α u (cell 1 ▷ K ≫ D) := by
    refine ⟨h₁, ?_, ?_⟩
    · rw [MiddleDeltaCell.overlap, ud, ← comp_whiskerRight_assoc, ← first_overlap,
        comp_whiskerRight_assoc]
    · rw [MiddleDeltaCell.lower, ux]
      exact h₃
  obtain ⟨v, hv⟩ := (MiddleDeltaCell.familyEquiv f g η ε α K).surjective
    ⟨(u, cell 1 ▷ K ≫ D), hm⟩
  have e' := congrArg Subtype.val hv
  rw [MiddleDeltaCell.familyEquiv_val] at e'
  obtain ⟨vu, vd⟩ := Prod.mk.inj e'
  obtain ⟨w, wd⟩ := JointTetrahedron.exists_family T _ h₂
  have he : w ≫ missing T = v ≫ M := by
    apply Eq.symm
    apply (MiddleDeltaCell.same_face f g η ε α T v w).mp
    rw [vd, wd, ← comp_whiskerRight_assoc, second_overlap, comp_whiskerRight_assoc]
  let z : K ⟶ U := pullback.lift w v he
  have zt : z ≫ t = w := pullback.lift_fst ..
  have zm : z ≫ m = v := pullback.lift_snd ..
  refine ⟨z, ?_, ?_⟩
  · rw [gamma, zm, ← Category.assoc, vu, ux]
  · obtain ⟨a, b, c⟩ := cells f g η ε α β z
    apply family_ext
    intro j
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
    · rw [a, zm, vu, ud]
    · rw [b, zm, vd]
    · rw [c, zt, wd]

/-- Classification by the actual diagrams with variable γ and δ. -/
def diagramEquiv (K : SSet.{v}) : (K ⟶ U) ≃ Diagrams f g η ε α β K := by
  apply Equiv.ofBijective (fun z ↦ ⟨(gamma f g η ε α β z, family f g η ε α β z),
    family_boundary f g η ε α β z⟩)
  constructor
  · intro z w h
    exact family_extensionality f g η ε α β z w
      (congrArg (fun u ↦ u.val.1) h) (congrArg (fun u ↦ u.val.2) h)
  · rintro ⟨⟨x, D⟩, h⟩
    obtain ⟨z, a, b⟩ := exists_family f g η ε α β x D h
    exact ⟨z, Subtype.ext (Prod.ext a b)⟩

theorem diagramEquiv_val (z : K ⟶ U) :
    (diagramEquiv f g η ε α β K z).val =
      (gamma f g η ε α β z, family f g η ε α β z) := by rfl

variable [Quasicategory (sHom Y X)]

local notation "I" => inclusion f g η ε α β

/-- The actual pair of prisms carried by the comparison. -/
theorem inclusion_diagrams (a : K ⟶ tetrahedra f g η ε α β) :
    Gamma.family A (gamma f g η ε α β (a ≫ I)) = fst _ K ≫ Gamma.chosen A ∧
    family f g η ε α β (a ≫ I) = Normalized.assemble f g η ε α β a := by
  obtain ⟨u, _⟩ := MiddleDeltaCell.include_spec f g η ε α
  obtain ⟨x, y⟩ := FirstDeltaCell.center_spec f g η ε α (extensions O)
  constructor
  · rw [gamma, Category.assoc a, inclusion_middle, ← Category.assoc a,
      Category.assoc (a ≫ first O T), ← Category.assoc J, u, x, Gamma.family,
      Category.assoc (a ≫ first O T),
      uncurry_natural_left, ← Gamma.family, Gamma.center_family,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · obtain ⟨c₀, c₁, c₂⟩ := cells f g η ε α β (a ≫ I)
    obtain ⟨d₀, d₁, d₂⟩ := Normalized.assemble_cells f g η ε α β a
    apply family_ext
    intro j
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
    · rw [c₀, d₀, Category.assoc a, inclusion_middle, ← Category.assoc a,
        Category.assoc, u, FirstDeltaCell.family_natural, y,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [c₁, d₁, Category.assoc a, inclusion_middle, ← Category.assoc a,
        MiddleDeltaCell.include_family]
      rfl
    · rw [c₂, d₂, Category.assoc a, inclusion_last]
      rfl

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.AdjunctionPrisms
