module

public import LeanFormalizations.InfinityCosmos.FirstDeltaCell
import all LeanFormalizations.Quasicategories.InverseKanHomotopyInvariance
import all LeanFormalizations.InfinityCosmos.FirstDeltaCell
import all LeanFormalizations.InfinityCosmos.AdjunctionGammaPrism
import all LeanFormalizations.InfinityCosmos.AdjunctionTetrahedra
import all LeanFormalizations.InfinityCosmos.JointTetrahedronFamilies
import all LeanFormalizations.Quasicategories.TrianglePrismGluing

/-!
# The middle tetrahedron of δ

In [A2 §3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#3-comparing-the-next-path)
the middle cell has vertices (0,1,1′,2′). Its 012 and 023 faces vary
together. The rim of 013 stays fixed, so the comparison to ω is over
the same space of possible common faces.

We use the [inner horn colimit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean#L348-L427)
by Joël Riou and Nick Ward (Mathlib, Apache-2.0).
-/

public section

open CategoryTheory SimplicialCategory SSet Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst whiskerRight_fst_assoc)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.MiddleDeltaCell

open HomotopyTwoCategory Quasicategories TrianglePrism SimplicialSquareGluing
open PrescribedTriangle JointTetrahedron

noncomputable section

private abbrev corner : (Δ[2] : SSet.{v}) ⟶ prism :=
  triangle10 ≫ stdSimplex.δ 1 ▷ Δ[1]

private theorem corner_edges (i : Fin 3) (hi : i ≠ 1) :
    ∃ t : Δ[1] ⟶ (Gamma.frame.{v} : SSet), t ≫ Gamma.frame.ι = stdSimplex.δ i ≫ corner := by
  obtain rfl | rfl : i = 2 ∨ i = 0 := by revert i; decide
  · refine ⟨CartesianMonoidalCategory.lift (stdSimplex.δ 1)
      (stdSimplex.σ 0 ≫ boundary.ι 1) ≫
      Subcomplex.unionProd.ι₁ (horn 2 1) (boundary 1), ?_⟩
    rw [Category.assoc, Subcomplex.unionProd.ι₁_ι, CartesianMonoidalCategory.lift_whiskerLeft,
      Category.assoc, boundary.ι_ι]
    apply CartesianMonoidalCategory.hom_ext <;> decide
  · refine ⟨stdSimplex.δ 0 ≫ triangle10 ≫ horn.ι 1 0 (by decide) ▷ Δ[1] ≫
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
local notation "Q" => sHom Y Y
local notation "F" => eHomWhiskerLeft SSet Y (f : X ⟶ Y)
local notation "O" => omega f g η ε α
local notation "B" => FirstDeltaCell.space f g η ε α
local notation "p" => FirstDeltaCell.projection f g η ε α
local notation "R" => rim (doubleWhisker f g η) (counitDiagonal f g ε) ε

variable {K : SSet.{v}}

/-- On (0,1,1′) take the second half of the free square. -/
def lower (x : K ⟶ B) : Δ[2] ⊗ K ⟶ Q :=
  corner ▷ K ≫ Gamma.family A (x ≫ p) ≫ F

/-- The shared face (0,1′,2′) is part of the first tetrahedron. -/
def overlap (x : K ⟶ B) : Δ[2] ⊗ K ⟶ Q :=
  stdSimplex.δ 1 ▷ K ≫ FirstDeltaCell.family f g η ε α x

theorem lower_edges (x : K ⟶ B) (i : Fin 3) (hi : i ≠ 1) :
    stdSimplex.δ i ▷ K ≫ lower f g η ε α x =
      fst _ K ≫ stdSimplex.δ i ≫ horn₃₂.ι₃ ≫ (O).diagram := by
  obtain ⟨t, ht⟩ := corner_edges.{v} i hi
  rw [lower, ← comp_whiskerRight_assoc, ← ht, comp_whiskerRight_assoc,
    ← Category.assoc (Gamma.frame.ι ▷ K), Gamma.family_frame, Category.assoc,
    whiskerRight_fst_assoc, Category.assoc Gamma.frame.ι, ← Category.assoc t Gamma.frame.ι, ht,
    corner]
  simp only [Category.assoc, (Gamma.whiskered_side f g η ε α).2]

theorem overlap_edges (x : K ⟶ B) (i : Fin 3) (hi : i ≠ 2) :
    stdSimplex.δ i ▷ K ≫ overlap f g η ε α x =
      fst _ K ≫ stdSimplex.δ i ≫ horn₃₂.ι₁ ≫ (O).diagram := by
  obtain ⟨a, b, _⟩ := FirstDeltaCell.family_boundary f g η ε α x
  rw [overlap, ← comp_whiskerRight_assoc, (omega_faces f g η ε α).2.2]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by revert i; decide
  · rw [show stdSimplex.δ 0 ≫ stdSimplex.δ 1 = stdSimplex.δ 0 ≫ stdSimplex.δ (n := 2) 0 by
          decide, comp_whiskerRight_assoc, a, whiskerRight_fst_assoc]
  · rw [show stdSimplex.δ 1 ≫ stdSimplex.δ 1 = stdSimplex.δ 1 ≫ stdSimplex.δ (n := 2) 2 by
          decide, comp_whiskerRight_assoc, b, whiskerRight_fst_assoc]

/-- The 02 edge varies with the diagonal of the free square. -/
theorem diagonal (x : K ⟶ B) :
    stdSimplex.δ 2 ▷ K ≫ overlap f g η ε α x = stdSimplex.δ 1 ▷ K ≫ lower f g η ε α x := by
  have h := (FirstDeltaCell.family_boundary f g η ε α x).2.2
  have eq : stdSimplex.δ 1 ≫ FirstDeltaCell.corner.{v} = stdSimplex.δ 1 ≫ corner := by
    apply CartesianMonoidalCategory.hom_ext <;> decide
  rw [overlap, ← comp_whiskerRight_assoc, show stdSimplex.δ 2 ≫ stdSimplex.δ 1 =
    stdSimplex.δ 1 ≫ stdSimplex.δ (n := 2) 3 by decide, comp_whiskerRight_assoc, h,
    FirstDeltaCell.face, lower, ← comp_whiskerRight_assoc, eq, comp_whiskerRight_assoc]

private theorem exists_horn :
    ∃ h : (Λ[3, 2] : SSet) ⊗ B ⟶ Q,
      horn₃₂.ι₀ ▷ B ≫ h = fst _ B ≫ horn₃₂.ι₀ ≫ (O).diagram ∧
      horn₃₂.ι₁ ▷ B ≫ h = overlap f g η ε α (𝟙 B) ∧
      horn₃₂.ι₃ ▷ B ≫ h = lower f g η ε α (𝟙 B) := by
  have eq (i j : Fin 3) (k : Fin 4) (hk : k ≠ 2) (e : stdSimplex.δ i ≫ stdSimplex.δ 0 =
      stdSimplex.δ j ≫ stdSimplex.δ (n := 2) k) :
      stdSimplex.δ i ≫ horn₃₂.ι₀ = stdSimplex.δ j ≫ horn.ι 2 k hk := by
    rw [← cancel_mono (horn 3 2).ι, Category.assoc, Category.assoc, horn.ι_ι, horn.ι_ι]
    exact e
  obtain ⟨h, ha, hb, hc⟩ := horn₃₂.exists_desc
    (transpose (fst _ B ≫ horn₃₂.ι₀ ≫ (O).diagram))
    (transpose (overlap f g η ε α (𝟙 B))) (transpose (lower f g η ε α (𝟙 B)))
    (by rw [← transpose_pre, ← transpose_pre, diagonal])
    (by rw [← transpose_pre, ← transpose_pre, lower_edges _ _ _ _ _ _ _ (by decide),
          whiskerRight_fst_assoc, ← Category.assoc (stdSimplex.δ 2),
          eq 2 0 3 (by decide) (by decide), Category.assoc])
    (by rw [← transpose_pre, ← transpose_pre, overlap_edges _ _ _ _ _ _ _ (by decide),
          whiskerRight_fst_assoc, ← Category.assoc (stdSimplex.δ 0),
          eq 0 0 1 (by decide) (by decide), Category.assoc])
  refine ⟨transpose.symm h, ?_, ?_, ?_⟩ <;> apply transpose.injective <;>
    rw [transpose_pre, Equiv.apply_symm_apply]
  · exact ha
  · exact hb
  · exact hc

/-- The horn over the entire space of the preceding choices. -/
def hornFamily : (Λ[3, 2] : SSet) ⊗ B ⟶ Q := (exists_horn f g η ε α).choose

local notation "H" => hornFamily f g η ε α

theorem faces (x : K ⟶ B) :
    horn₃₂.ι₀ ▷ K ≫ (Λ[3, 2] : SSet) ◁ x ≫ H = fst _ K ≫ horn₃₂.ι₀ ≫ (O).diagram ∧
    horn₃₂.ι₁ ▷ K ≫ (Λ[3, 2] : SSet) ◁ x ≫ H = overlap f g η ε α x ∧
    horn₃₂.ι₃ ▷ K ≫ (Λ[3, 2] : SSet) ◁ x ≫ H = lower f g η ε α x := by
  obtain ⟨a, b, c⟩ := (exists_horn f g η ε α).choose_spec
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc horn₃₂.ι₁,
    ← whisker_exchange_assoc horn₃₂.ι₃, hornFamily, a, b, c,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc, overlap, whisker_exchange_assoc,
    ← FirstDeltaCell.family_natural, Category.comp_id, lower, whisker_exchange_assoc,
    Category.id_comp, Gamma.family, ← Category.assoc (prism ◁ x), ← uncurry_natural_left,
    lower, Gamma.family, Category.assoc x]
  exact ⟨rfl, rfl, rfl⟩

theorem fixed_rim (x : K ⟶ B) :
    rimInHorn ▷ K ≫ (Λ[3, 2] : SSet) ◁ x ≫ H = fst _ K ≫ R := by
  obtain ⟨a, b, c⟩ := faces f g η ε α x
  apply transpose.injective
  apply boundary.hom_ext
  intro i
  rw [← transpose_pre, ← transpose_pre, ← comp_whiskerRight_assoc,
    whiskerRight_fst_assoc, ← (O).fixed, ← Category.assoc (boundary.ι i)]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  · rw [edge13, comp_whiskerRight_assoc, a, whiskerRight_fst_assoc, Category.assoc]
  · rw [edge03, comp_whiskerRight_assoc, b, overlap_edges _ _ _ _ _ _ _ (by decide),
      Category.assoc]
  · rw [edge01, comp_whiskerRight_assoc, c, lower_edges _ _ _ _ _ _ _ (by decide),
      Category.assoc]

/-- The three face prescriptions on the middle cell. -/
def Boundary (x : K ⟶ B) (D : Δ[3] ⊗ K ⟶ Q) : Prop :=
  stdSimplex.δ 0 ▷ K ≫ D = fst _ K ≫ horn₃₂.ι₀ ≫ (O).diagram ∧
  stdSimplex.δ 1 ▷ K ≫ D = overlap f g η ε α x ∧
  stdSimplex.δ 3 ▷ K ≫ D = lower f g η ε α x

theorem boundary_iff (x : K ⟶ B) (D : Δ[3] ⊗ K ⟶ Q) :
    curry D ≫ (pre (horn 3 2).ι).app Q = x ≫ curry H ↔ Boundary f g η ε α x D := by
  obtain ⟨a, b, c⟩ := faces f g η ε α x
  rw [← uncurry_injective.eq_iff, uncurry_pre_app, uncurry_natural_left,
    uncurry_curry, uncurry_curry, Boundary, ← a, ← b, ← c]
  have test (j : Fin 4) (hj : j ≠ 2) :
      horn.ι 2 j hj ▷ K ≫ (horn 3 2).ι ▷ K ≫ D =
        horn.ι 2 j hj ▷ K ≫ (Λ[3, 2] : SSet) ◁ x ≫ H ↔
      stdSimplex.δ j ▷ K ≫ D = horn.ι 2 j hj ▷ K ≫ (Λ[3, 2] : SSet) ◁ x ≫ H := by
    rw [← comp_whiskerRight_assoc, horn.ι_ι]
  constructor
  · intro h
    exact ⟨(test 0 (by decide)).mp (by rw [h]), (test 1 (by decide)).mp (by rw [h]),
      (test 3 (by decide)).mp (by rw [h])⟩
  · rintro ⟨d, e, l⟩
    apply transpose.injective
    apply horn.hom_ext'
    intro j hj
    rw [← transpose_pre, ← transpose_pre]
    apply congrArg transpose
    apply (test j hj).mpr
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 3 := by revert j; decide
    · exact d
    · exact e
    · exact l

/-- The γ prism together with the first two tetrahedra of δ. -/
abbrev space := Limits.pullback ((pre (horn 3 2).ι).app Q) (curry H)

abbrev projection := pullback.snd ((pre (horn 3 2).ι).app Q) (curry H)
abbrev full := pullback.fst ((pre (horn 3 2).ι).app Q) (curry H)

local notation "P" => projection f g η ε α
local notation "Triples" => space f g η ε α

/-- Underlying family of tetrahedra. -/
def family (z : K ⟶ Triples) : Δ[3] ⊗ K ⟶ Q := uncurry (z ≫ full f g η ε α)

theorem family_natural {L : SSet.{v}} (z : K ⟶ Triples) (u : L ⟶ K) :
    family f g η ε α (u ≫ z) = Δ[3] ◁ u ≫ family f g η ε α z := by
  rw [family, family, Category.assoc, uncurry_natural_left]

theorem family_boundary (z : K ⟶ Triples) :
    Boundary f g η ε α (z ≫ P) (family f g η ε α z) := by
  rw [← boundary_iff, family, curry_uncurry, Category.assoc, Category.assoc, full,
    projection, pullback.condition]

/-- The classification uses ordinary maps for any parameter K. -/
def familyEquiv (K : SSet.{v}) :
    (K ⟶ Triples) ≃ {d : (K ⟶ B) × (Δ[3] ⊗ K ⟶ Q) // Boundary f g η ε α d.1 d.2} := by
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

theorem familyEquiv_val (z : K ⟶ Triples) :
    (familyEquiv f g η ε α K z).val = (z ≫ P, family f g η ε α z) := by rfl

theorem trivial_projection [Quasicategory (sHom Y Y)] :
    (MorphismProperty.monomorphisms SSet.{v}).rlp P :=
  (MorphismProperty.monomorphisms SSet.{v}).rlp.of_isPullback (IsPullback.of_hasPullback _ _)
    (innerAnodyneExtensions.horn_ι (n := 3) (i := 2) (by decide) (by decide)).rlp_pre

section

variable [Quasicategory (sHom Y Y)] [Quasicategory (sHom Y X)]

theorem kan_space : KanComplex Triples := by
  let := FirstDeltaCell.kan_space f g η ε α
  let : HomotopicalAlgebra.Fibration P := by
    rw [HomotopicalAlgebra.fibration_iff, modelCategoryQuillen.fibrations_eq]
    exact MorphismProperty.antitone_rlp modelCategoryQuillen.J_le_monomorphisms _
      (trivial_projection f g η ε α)
  exact HomotopicalAlgebra.isFibrant_of_fibration P

theorem contractible : HasSimplicialHomotopyInverse (P ≫ p ≫ Gamma.projection A) :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    ((MorphismProperty.monomorphisms SSet.{v}).rlp.comp_mem _ _
      (trivial_projection f g η ε α)
      ((MorphismProperty.monomorphisms SSet.{v}).rlp.comp_mem _ _
        (FirstDeltaCell.trivial_projection f g η ε α) (Gamma.trivial_projection A)))

end

/-- The whole boundary of 013 is constant throughout this space. -/
theorem family_rim (z : K ⟶ Triples) :
    (boundary 2).ι ▷ K ≫ stdSimplex.δ 2 ▷ K ≫ family f g η ε α z = fst _ K ≫ R := by
  have h := (boundary_iff f g η ε α _ _).mpr (family_boundary f g η ε α z)
  apply_fun uncurry at h
  rw [uncurry_pre_app, uncurry_natural_left, uncurry_curry, uncurry_curry] at h
  rw [← comp_whiskerRight_assoc, ← rimInHorn_ι, comp_whiskerRight_assoc, h, fixed_rim]

private theorem vertices :
    Function.Surjective ((boundary.{v} 2).ι.app (Opposite.op ⦋0⦌)) := by
  intro x
  have hx : x ∈ (boundary.{v} 2).obj (Opposite.op ⦋0⦌) := by
    rw [boundary_obj_eq_univ 0 2]
    trivial
  exact ⟨⟨x, hx⟩, rfl⟩

variable [Quasicategory (sHom Y Y)]

/-- The actual common-face coordinate. -/
def missing : Triples ⟶ middle R :=
  (prescribed_square (boundary 2).ι (point _ _ R) vertices).lift
    (curry (stdSimplex.δ 2 ▷ Triples ≫ family f g η ε α (𝟙 Triples)))
    (stdSimplex.isTerminalObj₀.from Triples)
    ((JointTetrahedron.restriction (boundary 2).ι R _).mpr
      (by rw [uncurry_curry, family_rim]))

theorem missing_family (z : K ⟶ Triples) :
    stdSimplex.δ 2 ▷ K ≫ family f g η ε α z =
      uncurry (z ≫ missing f g η ε α ≫ triangle R ≫ underlying Δ[2] Q) := by
  have h : missing f g η ε α ≫ triangle R ≫ underlying Δ[2] Q =
      curry (stdSimplex.δ 2 ▷ Triples ≫ family f g η ε α (𝟙 Triples)) :=
    (prescribed_square (boundary 2).ι (point _ _ R) vertices).lift_fst _ _ _
  rw [h, uncurry_natural_left, uncurry_curry, whisker_exchange_assoc,
    ← family_natural, Category.comp_id]

/-- Equality with the missing triangle of an arbitrary compatible horn,
in particular τ, is equality of the ordinary 013 families. -/
theorem same_face (t : Side R) (z : K ⟶ Triples) (a : K ⟶ extensions t) :
    stdSimplex.δ 2 ▷ K ≫ family f g η ε α z =
      stdSimplex.δ 2 ▷ K ≫ JointTetrahedron.family t a ↔
    z ≫ missing f g η ε α = a ≫ JointTetrahedron.missing t := by
  rw [missing_family, JointTetrahedron.face, uncurry_injective.eq_iff]
  constructor
  · intro h
    apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    apply (cancel_mono (underlying Δ[2] Q)).mp
    simpa only [Category.assoc] using h
  · intro h
    rw [← Category.assoc, ← Category.assoc a, h]

variable [Quasicategory (sHom Y X)]

local notation "base" => FirstDeltaCell.center f g η ε α

omit [Quasicategory (sHom Y Y)] in
/-- At the specified center the boundary conditions are exactly the ω horn. -/
theorem center_iff (D : Δ[3] ⊗ K ⟶ Q) :
    Boundary f g η ε α (base K) D ↔
      (horn 3 2).ι ▷ K ≫ D = fst _ K ≫ (O).diagram := by
  obtain ⟨a, b⟩ := FirstDeltaCell.center_spec f g η ε α K
  rw [Boundary, overlap, lower, a, b, Gamma.center_family, Category.assoc,
    whiskerRight_fst_assoc, whiskerRight_fst_assoc, corner, Category.assoc triangle10,
    (Gamma.whiskered_side f g η ε α).2, (Normalized.firstCell_faces f g ε).2.1,
    horn_iff, (omega_faces f g η ε α).2.2]
  tauto

/-- Keep the given ω and set the previous two choices to the specified ones. -/
def includeOmega : extensions O ⟶ Triples :=
  (familyEquiv f g η ε α _).symm
    ⟨(base _, JointTetrahedron.family O (𝟙 _)),
      (center_iff f g η ε α _).mpr (family_horn O _)⟩

local notation "J" => includeOmega f g η ε α

omit [Quasicategory (sHom Y Y)] in
theorem include_spec :
    J ≫ P = base (extensions O) ∧
      family f g η ε α J = JointTetrahedron.family O (𝟙 _) := by
  have h := familyEquiv_val f g η ε α J
  rw [includeOmega, Equiv.apply_symm_apply] at h
  exact Prod.mk.inj h.symm

omit [Quasicategory (sHom Y Y)] in
theorem include_family (a : K ⟶ extensions O) :
    family f g η ε α (a ≫ J) = JointTetrahedron.family O a := by
  rw [family_natural, (include_spec f g η ε α).2, JointTetrahedron.family,
    Category.id_comp, ← uncurry_natural_left]
  rfl

theorem include_missing : J ≫ missing f g η ε α = JointTetrahedron.missing O := by
  have h := (same_face f g η ε α O J (𝟙 _)).mp (by rw [(include_spec f g η ε α).2])
  rwa [Category.id_comp] at h

theorem include_equivalence : HasSimplicialHomotopyInverse J := by
  let := kan_extensions O
  let := kan_space f g η ε α
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let r := P ≫ p ≫ Gamma.projection A
  have hr : HasSimplicialHomotopyInverse r := contractible f g η ε α
  have he : HasSimplicialHomotopyInverse (J ≫ r) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (J ≫ r) (JointTetrahedron.projection O)]
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (JointTetrahedron.trivial_projection O)
  exact InverseLimitMatching.homotopyInverse_of_comp_right J r hr he

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.MiddleDeltaCell
