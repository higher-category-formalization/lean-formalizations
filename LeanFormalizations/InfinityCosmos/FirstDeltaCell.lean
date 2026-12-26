module

public import LeanFormalizations.InfinityCosmos.AdjunctionGammaPrism
import all LeanFormalizations.InfinityCosmos.AdjunctionGammaPrism
public import LeanFormalizations.Quasicategories.InnerAnodyneRestriction
import all LeanFormalizations.Quasicategories.TrianglePrismGluing

/-!
# The first tetrahedron of δ over the γ prism

In [A2 §3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#3-comparing-the-next-path)
the 012 face of (0,0′,1′,2′) varies with γ. The other prescribed faces
are the source degeneracy of the counit. We leave 023 free.
We use the [inner horn colimit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean#L254-L347)
by Joël Riou and Nick Ward (Mathlib, Apache-2.0).
-/

public section

open CategoryTheory SimplicialCategory SSet Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst whiskerRight_fst_assoc)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FirstDeltaCell

open HomotopyTwoCategory Quasicategories TrianglePrism SimplicialSquareGluing

noncomputable section

private abbrev corner : (Δ[2] : SSet.{v}) ⟶ prism :=
  triangle01 ≫ stdSimplex.δ 1 ▷ Δ[1]

private theorem corner_edges (i : Fin 3) (hi : i ≠ 1) :
    ∃ t : Δ[1] ⟶ (Gamma.frame.{v} : SSet), t ≫ Gamma.frame.ι = stdSimplex.δ i ≫ corner := by
  obtain rfl | rfl : i = 0 ∨ i = 2 := by revert i; decide
  · refine ⟨CartesianMonoidalCategory.lift (stdSimplex.δ 1)
      (stdSimplex.σ 0 ≫ boundary.ι 0) ≫
      Subcomplex.unionProd.ι₁ (horn 2 1) (boundary 1), ?_⟩
    rw [Category.assoc, Subcomplex.unionProd.ι₁_ι, CartesianMonoidalCategory.lift_whiskerLeft,
      Category.assoc, boundary.ι_ι]
    apply CartesianMonoidalCategory.hom_ext <;> decide
  · refine ⟨stdSimplex.δ 2 ≫ triangle01 ≫ horn.ι 1 2 (by decide) ▷ Δ[1] ≫
      Subcomplex.unionProd.ι₂ (horn 2 1) (boundary 1), ?_⟩
    rw [Category.assoc, Category.assoc, Category.assoc, Subcomplex.unionProd.ι₂_ι,
      ← comp_whiskerRight, horn.ι_ι]
    apply CartesianMonoidalCategory.hom_ext <;> decide

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε)

local notation "A" => SSet.yonedaEquiv.symm α.simplex
local notation "G" => Gamma.space A
local notation "Q" => sHom Y Y
local notation "F" => eHomWhiskerLeft SSet Y (f : X ⟶ Y)
local notation "s" => SSet.yonedaEquiv.symm (SimplicialObject.σ Q 0 ε.edge)

variable {K : SSet.{v}}

/-- The whole 012 face, including its variable diagonal. -/
def face (x : K ⟶ G) : Δ[2] ⊗ K ⟶ Q :=
  corner ▷ K ≫ Gamma.family A x ≫ F

theorem face_edges (x : K ⟶ G) (i : Fin 3) (hi : i ≠ 1) :
    stdSimplex.δ i ▷ K ≫ face f g η ε α x =
      fst _ K ≫ stdSimplex.δ i ≫ stdSimplex.δ 3 ≫ Normalized.firstCell f g ε := by
  obtain ⟨t, ht⟩ := corner_edges.{v} i hi
  rw [face, ← comp_whiskerRight_assoc, ← ht, comp_whiskerRight_assoc,
    ← Category.assoc (Gamma.frame.ι ▷ K), Gamma.family_frame, Category.assoc,
    whiskerRight_fst_assoc, Category.assoc Gamma.frame.ι, ← Category.assoc t Gamma.frame.ι, ht, corner,
    (Normalized.firstCell_faces f g ε).2.2.2]
  simp only [Category.assoc, (Gamma.whiskered_side f g η ε α).1]


private theorem exists_horn :
    ∃ h : (Λ[3, 1] : SSet) ⊗ G ⟶ Q,
      horn₃₁.ι₀ ▷ G ≫ h = fst _ G ≫ s ∧
      horn₃₁.ι₂ ▷ G ≫ h = fst _ G ≫ s ∧
      horn₃₁.ι₃ ▷ G ≫ h = face f g η ε α (𝟙 G) := by
  obtain ⟨d₀, _, d₂, _⟩ := Normalized.firstCell_faces f g ε
  have eq (i j : Fin 4) (a b : Fin 3)
      (e : stdSimplex.δ a ≫ stdSimplex.δ i = stdSimplex.δ b ≫ stdSimplex.δ j) :
      stdSimplex.δ a ≫ stdSimplex.δ i ≫ Normalized.firstCell f g ε =
        stdSimplex.δ b ≫ stdSimplex.δ j ≫ Normalized.firstCell f g ε := by
    rw [← Category.assoc, e, Category.assoc]
  obtain ⟨h, ha, hb, hc⟩ := horn₃₁.exists_desc (transpose (fst _ G ≫ s))
    (transpose (fst _ G ≫ s)) (transpose (face f g η ε α (𝟙 G)))
    (by rw [← transpose_pre, ← transpose_pre, face_edges _ _ _ _ _ _ _ (by decide),
          whiskerRight_fst_assoc, ← d₀, eq 0 3 2 0 (by decide)])
    (by rw [← transpose_pre, ← transpose_pre, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
          ← d₀, eq 0 2 1 0 (by decide), d₂, d₀])
    (by rw [← transpose_pre, ← transpose_pre, face_edges _ _ _ _ _ _ _ (by decide),
          whiskerRight_fst_assoc, ← d₂, eq 2 3 2 2 (by decide)])
  refine ⟨transpose.symm h, ?_, ?_, ?_⟩ <;> apply transpose.injective <;>
    rw [transpose_pre, Equiv.apply_symm_apply]
  · exact ha
  · exact hb
  · exact hc


/-- The universal inner horn omitting vertex 0′. -/
def hornFamily : (Λ[3, 1] : SSet) ⊗ G ⟶ Q :=
  (exists_horn f g η ε α).choose

/-- Restricting a family of tetrahedra to the three given faces. -/
def Boundary (x : K ⟶ G) (D : Δ[3] ⊗ K ⟶ Q) : Prop :=
  stdSimplex.δ 0 ▷ K ≫ D = fst _ K ≫ s ∧
  stdSimplex.δ 2 ▷ K ≫ D = fst _ K ≫ s ∧
  stdSimplex.δ 3 ▷ K ≫ D = face f g η ε α x

local notation "H" => hornFamily f g η ε α

theorem face_natural {L : SSet.{v}} (x : K ⟶ G) (u : L ⟶ K) :
    Δ[2] ◁ u ≫ face f g η ε α x = face f g η ε α (u ≫ x) := by
  rw [face, face, whisker_exchange_assoc, Gamma.family, Gamma.family, Category.assoc u,
    uncurry_natural_left u, Category.assoc (prism ◁ u)]

theorem boundary_iff (x : K ⟶ G) (D : Δ[3] ⊗ K ⟶ Q) :
    curry D ≫ (pre (horn 3 1).ι).app Q = x ≫ curry H ↔ Boundary f g η ε α x D := by
  obtain ⟨h₀, h₂, h₃⟩ := (exists_horn f g η ε α).choose_spec
  change horn₃₁.ι₀ ▷ G ≫ H = _ at h₀
  change horn₃₁.ι₂ ▷ G ≫ H = _ at h₂
  change horn₃₁.ι₃ ▷ G ≫ H = _ at h₃
  rw [← uncurry_injective.eq_iff, uncurry_pre_app, uncurry_natural_left,
    uncurry_curry, uncurry_curry]
  have test (j : Fin 4) (hj : j ≠ 1) :
      horn.ι 1 j hj ▷ K ≫ (horn 3 1).ι ▷ K ≫ D =
        horn.ι 1 j hj ▷ K ≫ (Λ[3, 1] : SSet) ◁ x ≫ H ↔
      stdSimplex.δ j ▷ K ≫ D = Δ[2] ◁ x ≫ horn.ι 1 j hj ▷ G ≫ H := by
    rw [← comp_whiskerRight_assoc, horn.ι_ι, whisker_exchange_assoc]
  have t₀ := test 0 (by decide)
  have t₂ := test 2 (by decide)
  have t₃ := test 3 (by decide)
  rw [h₀, CartesianMonoidalCategory.whiskerLeft_fst_assoc] at t₀
  rw [h₂, CartesianMonoidalCategory.whiskerLeft_fst_assoc] at t₂
  rw [h₃, face_natural, Category.comp_id] at t₃
  constructor
  · intro h
    exact ⟨t₀.mp (by rw [h]), t₂.mp (by rw [h]), t₃.mp (by rw [h])⟩
  · rintro ⟨a, b, c⟩
    apply transpose.injective
    apply horn.hom_ext'
    intro j hj
    rw [← transpose_pre, ← transpose_pre]
    apply congrArg transpose
    obtain rfl | rfl | rfl : j = 0 ∨ j = 2 ∨ j = 3 := by revert j; decide
    · exact t₀.mpr a
    · exact t₂.mpr b
    · exact t₃.mpr c


/-- Pairs consisting of γ and the first tetrahedron of δ. -/
abbrev space := Limits.pullback ((pre (horn 3 1).ι).app Q) (curry H)

abbrev projection := pullback.snd ((pre (horn 3 1).ι).app Q) (curry H)
abbrev full := pullback.fst ((pre (horn 3 1).ι).app Q) (curry H)

local notation "P" => projection f g η ε α
local notation "Pairs" => space f g η ε α

/-- Underlying family of tetrahedra. -/
def family (z : K ⟶ Pairs) : Δ[3] ⊗ K ⟶ Q := uncurry (z ≫ full f g η ε α)

theorem family_natural {L : SSet.{v}} (z : K ⟶ Pairs) (u : L ⟶ K) :
    family f g η ε α (u ≫ z) = Δ[3] ◁ u ≫ family f g η ε α z := by
  rw [family, family, Category.assoc, uncurry_natural_left]

theorem family_boundary (z : K ⟶ Pairs) :
    Boundary f g η ε α (z ≫ P) (family f g η ε α z) := by
  rw [← boundary_iff, family, curry_uncurry, Category.assoc, Category.assoc, full,
    projection, pullback.condition]

/-- The classification uses ordinary maps for any parameter K. -/
def familyEquiv (K : SSet.{v}) :
    (K ⟶ Pairs) ≃ {p : (K ⟶ G) × (Δ[3] ⊗ K ⟶ Q) // Boundary f g η ε α p.1 p.2} := by
  apply Equiv.ofBijective (fun z ↦ ⟨(z ≫ P, family f g η ε α z), family_boundary f g η ε α z⟩)
  constructor
  · intro z w h
    apply pullback.hom_ext
    · exact uncurry_injective (congrArg (fun a ↦ a.val.2) h)
    · exact congrArg (fun a ↦ a.val.1) h
  · rintro ⟨⟨x, D⟩, h⟩
    refine ⟨pullback.lift (curry D) x ((boundary_iff f g η ε α x D).mpr h),
      Subtype.ext (Prod.ext (pullback.lift_snd ..) ?_)⟩
    change family f g η ε α _ = D
    rw [family, full, pullback.lift_fst, uncurry_curry]

theorem familyEquiv_val (z : K ⟶ Pairs) :
    (familyEquiv f g η ε α K z).val = (z ≫ P, family f g η ε α z) := by rfl

theorem trivial_projection [Quasicategory (sHom Y Y)] :
    (MorphismProperty.monomorphisms SSet.{v}).rlp P :=
  (MorphismProperty.monomorphisms SSet.{v}).rlp.of_isPullback (IsPullback.of_hasPullback _ _)
    (innerAnodyneExtensions.horn_ι (n := 3) (i := 1) (by decide) (by decide)).rlp_pre

section

variable [Quasicategory (sHom Y Y)] [Quasicategory (sHom Y X)]

theorem kan_space : KanComplex Pairs := by
  let := Gamma.kan_space A
  let : HomotopicalAlgebra.Fibration P := by
    rw [HomotopicalAlgebra.fibration_iff, modelCategoryQuillen.fibrations_eq]
    exact MorphismProperty.antitone_rlp modelCategoryQuillen.J_le_monomorphisms _
      (trivial_projection f g η ε α)
  exact HomotopicalAlgebra.isFibrant_of_fibration P

theorem contractible : HasSimplicialHomotopyInverse (P ≫ Gamma.projection A) :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    ((MorphismProperty.monomorphisms SSet.{v}).rlp.comp_mem _ _
      (trivial_projection f g η ε α) (Gamma.trivial_projection A))

end


/-- At the chosen γ the double degeneracy prescribes the entire first cell. -/
theorem center_boundary (K : SSet.{v}) [Quasicategory (sHom Y X)] :
    Boundary f g η ε α (Gamma.center A K) (fst _ K ≫ Normalized.firstCell f g ε) := by
  obtain ⟨d₀, _, d₂, d₃⟩ := Normalized.firstCell_faces f g ε
  rw [Boundary, face, Gamma.center_family, Category.assoc, whiskerRight_fst_assoc,
    whiskerRight_fst_assoc, whiskerRight_fst_assoc, whiskerRight_fst_assoc, d₀, d₂, d₃,
    corner, Category.assoc triangle01, (Gamma.whiskered_side f g η ε α).1]
  exact ⟨rfl, rfl, rfl⟩

variable [Quasicategory (sHom Y X)]

def center (K : SSet.{v}) : K ⟶ Pairs :=
  (familyEquiv f g η ε α K).symm ⟨(Gamma.center A K, fst _ K ≫ Normalized.firstCell f g ε),
    center_boundary f g η ε α K⟩

theorem center_spec (K : SSet.{v}) :
    center f g η ε α K ≫ P = Gamma.center A K ∧
    family f g η ε α (center f g η ε α K) = fst _ K ≫ Normalized.firstCell f g ε := by
  have e := familyEquiv_val f g η ε α (center f g η ε α K)
  rw [center, Equiv.apply_symm_apply] at e
  exact Prod.mk.inj e.symm

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FirstDeltaCell
