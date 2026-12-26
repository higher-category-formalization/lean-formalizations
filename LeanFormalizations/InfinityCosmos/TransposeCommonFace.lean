module

public import LeanFormalizations.InfinityCosmos.TransposeTrianglePairs
import all LeanFormalizations.InfinityCosmos.TransposeTrianglePairs
public import LeanFormalizations.InfinityCosmos.AdjunctionHornFamilies
import all LeanFormalizations.InfinityCosmos.AdjunctionTetrahedra
import all LeanFormalizations.InfinityCosmos.JointTetrahedronFamilies
import all LeanFormalizations.InfinityCosmos.PrescribedTrianglePaths
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.MiddleDeltaCell
import all LeanFormalizations.Quasicategories.TrianglePrismGluing

/-!
# From transpose pairs to the common triangle

At k = ε in [A2 §3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#3-comparing-the-next-path)
keep γ and δ in the pair space free. A tetrahedron with 012 = fγ and
123 the first counit square triangle relates δ on 023 to μ on 013.
Filling either inner horn permits arbitrary relative parameter families.

The [horn colimits](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean)
are by Joël Riou and Nick Ward (Mathlib, Apache-2.0).
-/

public section

open CategoryTheory SimplicialCategory SSet Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst whiskerRight_fst_assoc)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.TransposeCommonFace

open HomotopyTwoCategory Quasicategories PrescribedTriangle JointTetrahedron
open TrianglePrism SimplicialSquareGluing
open Transpose (fixed Pairs.gamma Pairs.delta)

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}

local notation "V" => SimplicialCategory.homEquiv'

variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  {K : SSet.{v}}

local notation "Q" => sHom Y Y
local notation "W" => eHomWhiskerLeft SSet Y (f : X ⟶ Y)
local notation "E" => rightFirst f g η
local notation "D₀" => rightSecond f g ε
local notation "G" => total E D₀
local notation "R" => rim (doubleWhisker f g η) (counitDiagonal f g ε) ε
local notation "S" => HornFamilies.firstSquare f g ε
local notation "M" => omegaMiddle f g ε

private theorem edges (x : K ⟶ G) :
    stdSimplex.δ 2 ▷ K ≫ uncurry (x ≫ triangles E D₀) ≫ W =
      fixed K (doubleWhisker f g η) ∧
    stdSimplex.δ 0 ▷ K ≫ uncurry (x ≫ triangles E D₀) ≫ W = fixed K M := by
  obtain ⟨a, b, _⟩ := triangle_edges E D₀ x
  constructor
  · rw [← Category.assoc, a, Transpose.fixed, Category.assoc, SSet.yonedaEquiv_symm_comp,
      Transpose.post_edge, Transpose.fixed, doubleWhisker_edge]
  · have e : (horizontal D₀ (Edge.id (V X Y f))).edge = (M).edge := by
      simp only [omegaMiddle, rightSecond, reindex]
      erw [horizontal_edge, horizontal_edge, horizontal_edge]
      exact (assocOne ε.edge (deg Y X g) (deg X Y f)).trans
        (congrArg (prodOne ε.edge) (compOne g f))
    rw [← Category.assoc, b, Transpose.fixed, Category.assoc, SSet.yonedaEquiv_symm_comp]
    exact congrArg (fun d ↦ fst _ K ≫ SSet.yonedaEquiv.symm d)
      ((Transpose.post_edge D₀ f).trans e)

private theorem square_edges (K : SSet.{v}) :
    stdSimplex.δ 2 ▷ K ≫ fst _ K ≫ S = fixed K M ∧
    stdSimplex.δ 0 ▷ K ≫ fst _ K ≫ S = fixed K ε ∧
    stdSimplex.δ 1 ▷ K ≫ fst _ K ≫ S = fixed K (counitDiagonal f g ε) := by
  let t := omegaSquare f g ε
  have u : S = SSet.yonedaEquiv.symm t.simplex := by rfl
  rw [u, whiskerRight_fst_assoc, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
    side_eq t.d₂, side_eq t.d₀, side_eq t.d₁]
  exact ⟨rfl, rfl, rfl⟩

variable [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]

local notation "B" => Transpose.Pairs.pairs f g η ε ε
local notation "p" => Transpose.Pairs.gamma f g η ε ε
local notation "q" => Transpose.Pairs.delta f g η ε ε

@[expose] def lower (x : K ⟶ B) := uncurry ((x ≫ p) ≫ triangles E D₀) ≫ W
@[expose] def overlap (x : K ⟶ B) := uncurry (x ≫ q)

private theorem exists_horn :
    ∃ h : (Λ[3, 2] : SSet) ⊗ B ⟶ Q,
      horn₃₂.ι₀ ▷ B ≫ h = fst _ B ≫ S ∧
      horn₃₂.ι₁ ▷ B ≫ h = overlap f g η ε (𝟙 B) ∧
      horn₃₂.ι₃ ▷ B ≫ h = lower f g η ε (𝟙 B) := by
  obtain ⟨a, b, _⟩ := square_edges f g ε B
  have h := (Transpose.Pairs.families f g η ε ε B (𝟙 B)).property
  rw [Transpose.Pairs.families_val] at h
  obtain ⟨h, ha, hb, hc⟩ := horn₃₂.exists_desc (transpose (fst _ B ≫ S))
    (transpose (overlap f g η ε (𝟙 B))) (transpose (lower f g η ε (𝟙 B)))
    (by rw [← transpose_pre, ← transpose_pre, lower, overlap, ← Category.assoc]
        exact congrArg transpose h.2.2.1)
    (by rw [← transpose_pre, ← transpose_pre, a, lower, (edges f g η ε _).2])
    (by rw [← transpose_pre, ← transpose_pre, b, overlap, h.2.2.2.1])
  refine ⟨transpose.symm h, ?_, ?_, ?_⟩ <;> apply transpose.injective <;>
    rw [transpose_pre, Equiv.apply_symm_apply]
  · exact ha
  · exact hb
  · exact hc

/-- The horn with δ on 023 and its shared edge with fγ free. -/
def hornFamily : (Λ[3, 2] : SSet) ⊗ B ⟶ Q := (exists_horn f g η ε).choose

local notation "H" => hornFamily f g η ε

theorem faces (x : K ⟶ B) :
    horn₃₂.ι₀ ▷ K ≫ (Λ[3, 2] : SSet) ◁ x ≫ H = fst _ K ≫ S ∧
    horn₃₂.ι₁ ▷ K ≫ (Λ[3, 2] : SSet) ◁ x ≫ H = overlap f g η ε x ∧
    horn₃₂.ι₃ ▷ K ≫ (Λ[3, 2] : SSet) ◁ x ≫ H = lower f g η ε x := by
  obtain ⟨a, b, c⟩ := (exists_horn f g η ε).choose_spec
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc horn₃₂.ι₁,
    ← whisker_exchange_assoc horn₃₂.ι₃, hornFamily, a, b, c,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  simp only [lower, overlap, Category.id_comp, Category.assoc,
    ← Category.assoc (Δ[2] ◁ x), ← uncurry_natural_left, and_self]

theorem fixed_rim (x : K ⟶ B) :
    rimInHorn ▷ K ≫ (Λ[3, 2] : SSet) ◁ x ≫ H = fst _ K ≫ R := by
  obtain ⟨a, b, c⟩ := faces f g η ε x
  have h := (Transpose.Pairs.families f g η ε ε K x).property
  rw [Transpose.Pairs.families_val] at h
  apply transpose.injective
  apply boundary.hom_ext
  intro i
  rw [← transpose_pre, ← transpose_pre, ← comp_whiskerRight_assoc,
    whiskerRight_fst_assoc]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  · rw [edge13, comp_whiskerRight_assoc, a, (square_edges f g ε K).2.2, rim₀]
  · rw [edge03, comp_whiskerRight_assoc, b, overlap, h.2.2.2.2, rim₁]
  · rw [edge01, comp_whiskerRight_assoc, c, lower, (edges f g η ε _).1, rim₂]

/-- The three face prescriptions on the middle cell. -/
@[expose] def Boundary (x : K ⟶ B) (D : Δ[3] ⊗ K ⟶ Q) : Prop :=
  stdSimplex.δ 0 ▷ K ≫ D = fst _ K ≫ S ∧
  stdSimplex.δ 1 ▷ K ≫ D = overlap f g η ε x ∧
  stdSimplex.δ 3 ▷ K ≫ D = lower f g η ε x

theorem boundary_iff (x : K ⟶ B) (D : Δ[3] ⊗ K ⟶ Q) :
    curry D ≫ (pre (horn 3 2).ι).app Q = x ≫ curry H ↔ Boundary f g η ε x D := by
  obtain ⟨a, b, c⟩ := faces f g η ε x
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

/-- The transpose pair together with a tetrahedron. -/
abbrev space := Limits.pullback ((pre (horn 3 2).ι).app Q) (curry H)

abbrev projection := pullback.snd ((pre (horn 3 2).ι).app Q) (curry H)
abbrev full := pullback.fst ((pre (horn 3 2).ι).app Q) (curry H)

local notation "P" => projection f g η ε
local notation "Triples" => space f g η ε

/-- Underlying family of tetrahedra. -/
def family (z : K ⟶ Triples) : Δ[3] ⊗ K ⟶ Q := uncurry (z ≫ full f g η ε)

theorem family_natural {L : SSet.{v}} (z : K ⟶ Triples) (u : L ⟶ K) :
    family f g η ε (u ≫ z) = Δ[3] ◁ u ≫ family f g η ε z := by
  rw [family, family, Category.assoc, uncurry_natural_left]

theorem family_boundary (z : K ⟶ Triples) :
    Boundary f g η ε (z ≫ P) (family f g η ε z) := by
  rw [← boundary_iff, family, curry_uncurry, Category.assoc, Category.assoc, full,
    projection, pullback.condition]

/-- The classification uses ordinary maps for any parameter K. -/
def familyEquiv (K : SSet.{v}) :
    (K ⟶ Triples) ≃ {d : (K ⟶ B) × (Δ[3] ⊗ K ⟶ Q) // Boundary f g η ε d.1 d.2} := by
  apply Equiv.ofBijective (fun z ↦ ⟨(z ≫ P, family f g η ε z), family_boundary f g η ε z⟩)
  constructor
  · intro z w h
    apply pullback.hom_ext
    · exact uncurry_injective (congrArg (fun a ↦ a.val.2) h)
    · exact congrArg (fun a ↦ a.val.1) h
  · rintro ⟨⟨x, D⟩, h⟩
    refine ⟨pullback.lift (curry D) x ((boundary_iff f g η ε x D).mpr h),
      Subtype.ext (Prod.ext (pullback.lift_snd ..) ?_)⟩
    change family f g η ε _ = D
    rw [family, full, pullback.lift_fst, uncurry_curry]

theorem familyEquiv_val (z : K ⟶ Triples) :
    (familyEquiv f g η ε K z).val = (z ≫ P, family f g η ε z) := by rfl

theorem trivial_projection :
    (MorphismProperty.monomorphisms SSet.{v}).rlp P :=
  (MorphismProperty.monomorphisms SSet.{v}).rlp.of_isPullback (IsPullback.of_hasPullback _ _)
    (innerAnodyneExtensions.horn_ι (n := 3) (i := 2) (by decide) (by decide)).rlp_pre

theorem family_rim (z : K ⟶ Triples) :
    (boundary 2).ι ▷ K ≫ stdSimplex.δ 2 ▷ K ≫ family f g η ε z = fst _ K ≫ R := by
  have h := (boundary_iff f g η ε _ _).mpr (family_boundary f g η ε z)
  apply_fun uncurry at h
  rw [uncurry_pre_app, uncurry_natural_left, uncurry_curry, uncurry_curry] at h
  rw [← comp_whiskerRight_assoc, ← rimInHorn_ι, comp_whiskerRight_assoc, h, fixed_rim]

/-- The actual common-face coordinate. -/
def missing : Triples ⟶ middle R :=
  (prescribed_square (boundary 2).ι (point _ _ R) MiddleDeltaCell.vertices).lift
    (curry (stdSimplex.δ 2 ▷ Triples ≫ family f g η ε (𝟙 Triples)))
    (stdSimplex.isTerminalObj₀.from Triples)
    ((JointTetrahedron.restriction (boundary 2).ι R _).mpr
      (by rw [uncurry_curry, family_rim]))

theorem missing_family (z : K ⟶ Triples) :
    stdSimplex.δ 2 ▷ K ≫ family f g η ε z =
      uncurry (z ≫ missing f g η ε ≫ triangle R ≫ underlying Δ[2] Q) := by
  have h : missing f g η ε ≫ triangle R ≫ underlying Δ[2] Q =
      curry (stdSimplex.δ 2 ▷ Triples ≫ family f g η ε (𝟙 Triples)) :=
    (prescribed_square (boundary 2).ι (point _ _ R) MiddleDeltaCell.vertices).lift_fst _ _ _
  rw [h, uncurry_natural_left, uncurry_curry, whisker_exchange_assoc,
    ← family_natural, Category.comp_id]

omit [Quasicategory (sHom Y X)] in
private theorem fill31 {L : SSet.{v}} (j : K ⟶ L) (hj : Mono j)
    (A B' C' : Δ[2] ⊗ L ⟶ Q) (d : Δ[3] ⊗ K ⟶ Q)
    (h₁₂ : stdSimplex.δ 2 ▷ L ≫ A = stdSimplex.δ 0 ▷ L ≫ C')
    (h₁₃ : stdSimplex.δ 1 ▷ L ≫ A = stdSimplex.δ 0 ▷ L ≫ B')
    (h₀₁ : stdSimplex.δ 2 ▷ L ≫ B' = stdSimplex.δ 2 ▷ L ≫ C')
    (e₀ : stdSimplex.δ 0 ▷ K ≫ d = Δ[2] ◁ j ≫ A)
    (e₂ : stdSimplex.δ 2 ▷ K ≫ d = Δ[2] ◁ j ≫ B')
    (e₃ : stdSimplex.δ 3 ▷ K ≫ d = Δ[2] ◁ j ≫ C') :
    ∃ D : Δ[3] ⊗ L ⟶ Q, Δ[3] ◁ j ≫ D = d ∧ stdSimplex.δ 0 ▷ L ≫ D = A ∧
      stdSimplex.δ 2 ▷ L ≫ D = B' ∧ stdSimplex.δ 3 ▷ L ≫ D = C' := by
  obtain ⟨h, ha, hb, hc⟩ := horn₃₁.exists_desc (transpose A) (transpose B') (transpose C')
    (by rw [← transpose_pre, ← transpose_pre, h₁₂])
    (by rw [← transpose_pre, ← transpose_pre, h₁₃])
    (by rw [← transpose_pre, ← transpose_pre, h₀₁])
  let u := transpose.symm h
  have side {i : Fin 4} {hi : i ≠ 1} {t : Δ[2] ⊗ L ⟶ Q}
      (e : horn.ι 1 i hi ≫ h = transpose t) : horn.ι 1 i hi ▷ L ≫ u = t := by
    apply transpose.injective
    rw [transpose_pre, show transpose u = h from Equiv.apply_symm_apply _ _]
    exact e
  have r : (horn 3 1).ι ▷ K ≫ d = (Λ[3, 1] : SSet) ◁ j ≫ u := by
    apply transpose.injective
    apply horn.hom_ext'
    intro i hi
    rw [← transpose_pre, ← transpose_pre, ← comp_whiskerRight_assoc, horn.ι_ι,
      ← whisker_exchange_assoc]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 2 ∨ i = 3 := by revert i; decide
    · rw [side ha, e₀]
    · rw [side hb, e₂]
    · rw [side hc, e₃]
  have sq : CommSq (curry d) j ((pre (horn 3 1).ι).app Q) (curry u) := by
    constructor
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_natural_left, uncurry_curry, uncurry_curry, r]
  have := (innerAnodyneExtensions.horn_ι (n := 3) (i := 1) (by decide)
    (by decide)).rlp_pre («Q» := Q) j hj
  have hu : (horn 3 1).ι ▷ L ≫ uncurry sq.lift = u := by
    rw [← uncurry_pre_app, sq.fac_right, uncurry_curry]
  have face {i : Fin 4} {hi : i ≠ 1} {t : Δ[2] ⊗ L ⟶ Q}
      (e : horn.ι 1 i hi ≫ h = transpose t) : stdSimplex.δ i ▷ L ≫ uncurry sq.lift = t := by
    have a := congrArg (horn.ι 1 i hi ▷ L ≫ ·) hu
    rw [← comp_whiskerRight_assoc, horn.ι_ι] at a
    exact a.trans (side e)
  exact ⟨_, by rw [← uncurry_natural_left, sq.fac_left, uncurry_curry], face ha, face hb, face hc⟩

omit [Quasicategory (sHom Y X)] in
private theorem middle_edges (w : K ⟶ middle R) :
    let b := uncurry (w ≫ triangle R ≫ underlying Δ[2] Q)
    stdSimplex.δ 2 ▷ K ≫ b = fixed K (doubleWhisker f g η) ∧
    stdSimplex.δ 0 ▷ K ≫ b = fixed K (counitDiagonal f g ε) ∧
    stdSimplex.δ 1 ▷ K ≫ b = fixed K ε := by
  have h : (boundary 2).ι ▷ K ≫ uncurry (w ≫ triangle R ≫ underlying Δ[2] Q) =
      fst _ K ≫ R := by
    apply (JointTetrahedron.restriction (boundary 2).ι R _).mp
    rw [Category.assoc, (prescribed_square (boundary 2).ι (point _ _ R)
      MiddleDeltaCell.vertices).w, ← Category.assoc]
    exact congrArg (· ≫ point _ _ R ≫ underlying _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have e (i : Fin 3) := congrArg (boundary.ι i ▷ K ≫ ·) h
  simp only [← comp_whiskerRight_assoc, boundary.ι_ι, whiskerRight_fst_assoc] at e
  exact ⟨by rw [e, rim₂], by rw [e, rim₀], by rw [e, rim₁]⟩

/-- Extend the common triangle relative to any given subfamily. First extend
the entire γ with its moving long edge, then recover δ as the 023 face. -/
theorem trivial_missing :
    (MorphismProperty.monomorphisms SSet.{v}).rlp (missing f g η ε) := by
  intro K L j hj
  constructor
  intro a w sq
  have := trivial_total E D₀ j hj
  have c : CommSq (a ≫ P ≫ p) j (terminal.from G) (terminal.from L) := ⟨terminal.hom_ext _ _⟩
  let y := c.lift
  obtain ⟨u, v, _⟩ := square_edges f g ε L
  obtain ⟨m, n⟩ := edges f g η ε y
  obtain ⟨r, s, t⟩ := middle_edges f g η ε w
  obtain ⟨a₀, a₁, a₃⟩ := family_boundary f g η ε a
  obtain ⟨D, hd, d₀, d₂, d₃⟩ := fill31 j hj (fst _ L ≫ S)
    (uncurry (w ≫ triangle R ≫ underlying Δ[2] Q)) (uncurry (y ≫ triangles E D₀) ≫ W)
    (family f g η ε a) (u.trans n.symm) ((square_edges f g ε L).2.2.trans s.symm)
    (r.trans m.symm) (by rw [a₀, CartesianMonoidalCategory.whiskerLeft_fst_assoc])
    (by rw [missing_family, ← Category.assoc, sq.w, Category.assoc, uncurry_natural_left])
    (by rw [a₃, lower, ← Category.assoc (Δ[2] ◁ j), ← uncurry_natural_left,
          ← Category.assoc j, show j ≫ y = _ from c.fac_left, Category.assoc a])
  have bd : Transpose.Pairs.Boundary f g η ε ε y (stdSimplex.δ 1 ▷ L ≫ D) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← comp_whiskerRight_assoc, show stdSimplex.δ 2 ≫ stdSimplex.δ 1 =
          stdSimplex.δ 1 ≫ stdSimplex.δ (n := 2) 3 by decide, comp_whiskerRight_assoc,
          d₃, ← Category.assoc, (triangle_edges E D₀ y).2.2]
    · rw [← comp_whiskerRight_assoc, show stdSimplex.δ 0 ≫ stdSimplex.δ 1 =
          stdSimplex.δ 0 ≫ stdSimplex.δ (n := 2) 0 by decide, comp_whiskerRight_assoc, d₀, v]
    · rw [← comp_whiskerRight_assoc, show stdSimplex.δ 1 ≫ stdSimplex.δ 1 =
          stdSimplex.δ 1 ≫ stdSimplex.δ (n := 2) 2 by decide, comp_whiskerRight_assoc, d₂, t]
  obtain ⟨x, hx⟩ := (Transpose.Pairs.diagramEquiv f g η ε ε L).surjective ⟨(_, _), bd⟩
  have eq := congrArg Subtype.val hx
  rw [Transpose.Pairs.diagramEquiv_val] at eq
  obtain ⟨hx₁, hx₂⟩ := Prod.mk.inj eq
  have hb : Boundary f g η ε x D := ⟨d₀, hx₂.symm, by rw [lower, hx₁, d₃]; rfl⟩
  obtain ⟨z, hz⟩ := (familyEquiv f g η ε L).surjective ⟨(x, D), hb⟩
  have he := congrArg Subtype.val hz
  rw [familyEquiv_val] at he
  obtain ⟨hz₁, hz₂⟩ := Prod.mk.inj he
  refine ⟨⟨⟨z, ?_, ?_⟩⟩⟩
  · apply (familyEquiv f g η ε K).injective
    apply Subtype.ext
    rw [familyEquiv_val, familyEquiv_val, family_natural, hz₂, hd, Category.assoc, hz₁]
    refine Prod.ext ?_ rfl
    change j ≫ x = a ≫ P
    apply (Transpose.Pairs.square f g η ε ε).hom_ext
    · apply uncurry_injective
      rw [Category.assoc, uncurry_natural_left, hx₂, whisker_exchange_assoc, hd, a₁]
      rfl
    · exact (Category.assoc j x p).trans ((congrArg (j ≫ ·) hx₁).trans
        (c.fac_left.trans (Category.assoc a P p).symm))
  · apply (prescribed_square (boundary 2).ι (point _ _ R) MiddleDeltaCell.vertices).hom_ext
      _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    apply uncurry_injective
    rw [Category.assoc, ← missing_family, hz₂, d₂]

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.TransposeCommonFace
