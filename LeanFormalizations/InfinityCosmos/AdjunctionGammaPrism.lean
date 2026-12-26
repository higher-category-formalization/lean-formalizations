module

public import LeanFormalizations.InfinityCosmos.NormalizedAdjunctionPrism
import all LeanFormalizations.InfinityCosmos.NormalizedAdjunctionPrism
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import LeanFormalizations.Quasicategories.InternalHomPushout
import all LeanFormalizations.InfinityCosmos.TransposeFacePrisms
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposeHomotopy
import all LeanFormalizations.Quasicategories.TrianglePrismGluing
import all LeanFormalizations.InfinityCosmos.JointTetrahedronFamilies

/-!
# The γ prism with the long side free

In [A2 §3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#3-comparing-the-next-path)
the ends and two short sides of γ are fixed. We construct the indicated
choice and compare its free square after whiskering with the 01 side of δ.
The full space of choices of γ alone is contractible. A comparison of
total spaces also needs control of the dependent δ choices.

The [inner anodyne product theorem](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Inner/PushoutProduct.lean#L117-L127)
is by Jack McKoen and Joël Riou (Mathlib, Apache-2.0).
-/

public section

open CategoryTheory SimplicialCategory SSet Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Gamma

open HomotopyTwoCategory Quasicategories TrianglePrism SimplicialSquareGluing PrescribedTriangle

noncomputable section

private def steps : Fin 3 → (Δ[3] ⟶ (Δ[2] : SSet.{v})) :=
  ![stdSimplex.σ 0, stdSimplex.σ 1, stdSimplex.σ 1]

private theorem exists_fold :
    ∃! d : prism.{v} ⟶ Δ[2], ∀ i, cell i ≫ d = steps i :=
  glue _ (by decide) (by decide)

/-- The lower vertices go to 0,1,1 and the upper vertices to 0,1,2. -/
def fold : prism.{v} ⟶ Δ[2] := exists_fold.exists.choose

private theorem cell_fold (i : Fin 3) : cell i ≫ fold.{v} = steps i :=
  exists_fold.exists.choose_spec i

variable {Q K : SSet.{v}} (a : (Δ[2] : SSet) ⟶ Q)

/-- The chosen γ for an arbitrary triangle. -/
def chosen : prism ⟶ Q := fold ≫ a

theorem ends : SSet.ι₀ ≫ chosen a = stdSimplex.σ 1 ≫ stdSimplex.δ 2 ≫ a ∧
    SSet.ι₁ ≫ chosen a = a := by
  rw [chosen, ← TrianglePrism.bottom, ← TrianglePrism.top, Category.assoc, Category.assoc,
    ← Category.assoc (cell 2), ← Category.assoc (cell 0), cell_fold, cell_fold]
  constructor
  · rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ a) (by decide)
  · rw [← Category.assoc, show stdSimplex.δ 0 ≫ steps.{v} 0 = 𝟙 _ by decide, Category.id_comp]

/-- The two halves of the constant square on the first edge. -/
theorem side01 :
    triangle01 ≫ stdSimplex.δ 2 ▷ Δ[1] ≫ chosen a = stdSimplex.σ 0 ≫ stdSimplex.δ 2 ≫ a ∧
    triangle10 ≫ stdSimplex.δ 2 ▷ Δ[1] ≫ chosen a = stdSimplex.σ 1 ≫ stdSimplex.δ 2 ≫ a := by
  rw [chosen, ← Category.assoc, ← Category.assoc triangle10,
    ← TrianglePrism.side01.1, ← TrianglePrism.side01.2]
  constructor <;> rw [← Category.assoc, Category.assoc _ (cell _) fold, cell_fold,
    ← Category.assoc (stdSimplex.σ _)] <;> exact congrArg (· ≫ a) (by decide)

/-- The minimum square repeats the source of the second edge on each half. -/
theorem side12 :
    triangle01 ≫ stdSimplex.δ 0 ▷ Δ[1] ≫ chosen a = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ a ∧
    triangle10 ≫ stdSimplex.δ 0 ▷ Δ[1] ≫ chosen a = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ a := by
  rw [chosen, ← Category.assoc, ← Category.assoc triangle10,
    ← TrianglePrism.side12.1, ← TrianglePrism.side12.2]
  constructor <;> rw [← Category.assoc, Category.assoc _ (cell _) fold, cell_fold,
    ← Category.assoc (stdSimplex.σ _)] <;> exact congrArg (· ≫ a) (by decide)

/-- The free side includes the whole original triangle. -/
theorem side02 :
    triangle01 ≫ stdSimplex.δ 1 ▷ Δ[1] ≫ chosen a = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ a ∧
    triangle10 ≫ stdSimplex.δ 1 ▷ Δ[1] ≫ chosen a = a := by
  rw [chosen, ← Category.assoc, ← Category.assoc triangle10,
    ← TrianglePrism.side02.1, ← TrianglePrism.side02.2]
  constructor <;> rw [← Category.assoc, Category.assoc _ (cell _) fold, cell_fold]
  · rw [← Category.assoc (stdSimplex.σ _)]
    exact congrArg (· ≫ a) (by decide)
  · rw [show stdSimplex.δ 1 ≫ steps.{v} 2 = 𝟙 _ by decide, Category.id_comp]

/-- The domain fixes both ends and the two short sides. -/
abbrev frame : prism.{v}.Subcomplex := (horn 2 1).unionProd (boundary 1)

theorem frame_inner : innerAnodyneExtensions frame.{v}.ι :=
  innerAnodyneExtensions_unionProd_ι' _ _
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))

private theorem vertices : Function.Surjective (frame.{v}.ι.app (Opposite.op ⦋0⦌)) := by
  intro x
  refine ⟨⟨x, (Subcomplex.mem_unionProd_iff _ _ x).mpr (.inl ?_)⟩, rfl⟩
  rw [boundary_obj_eq_univ 0 1]
  trivial

/-- All choices, including the 02 square. -/
abbrev space := prescribedExtensions frame.ι (point _ _ (frame.ι ≫ chosen a))

abbrev projection :=
  pullback.snd (extensionCoreRestriction frame.ι Q) (point _ _ (frame.ι ≫ chosen a))

abbrev full :=
  pullback.fst (extensionCoreRestriction frame.ι Q) (point _ _ (frame.ι ≫ chosen a))

/-- The actual underlying prism with parameter K. -/
def family (x : K ⟶ space a) : prism ⊗ K ⟶ Q :=
  uncurry (x ≫ full a ≫ underlying prism Q)

theorem family_frame (x : K ⟶ space a) :
    frame.ι ▷ K ≫ family a x = fst _ K ≫ frame.ι ≫ chosen a := by
  apply (JointTetrahedron.restriction frame.ι (frame.ι ≫ chosen a) _).mp
  rw [Category.assoc, Category.assoc, underlying, ← equivalenceCoreMap_ι]
  change x ≫ full a ≫ extensionCoreRestriction _ _ ≫ _ = _
  rw [full, pullback.condition_assoc, ← Category.assoc]
  exact congrArg (· ≫ point _ _ _ ≫ underlying _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

variable [Q.Quasicategory]

theorem trivial_projection : (MorphismProperty.monomorphisms SSet.{v}).rlp (projection a) :=
  (MorphismProperty.monomorphisms SSet.{v}).rlp.of_isPullback (IsPullback.of_hasPullback _ _)
    (rlp_monomorphisms_equivalenceCoreMap_of_categoricalEquivalences
      (quasicategoryIsofibrations_pre_of_mono frame.ι Q)
      ((categoricalEquivalences_iff_pre _).1 frame_inner.categoricalEquivalence Q))

theorem kan_space : (space a).KanComplex := by
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let := fibration_extensionCoreRestriction frame.ι Q
  let := kanFibration_pullback_snd (extensionCoreRestriction frame.ι Q)
    (point _ _ (frame.ι ≫ chosen a))
  exact HomotopicalAlgebra.isFibrant_of_fibration (projection a)

theorem contractible : HasSimplicialHomotopyInverse (projection a) :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivial_projection a)

/-- All ordinary families with this restriction occur, without a Kan
hypothesis on the parameter. -/
def familyEquiv (K : SSet.{v}) :
    (K ⟶ space a) ≃ {d : prism ⊗ K ⟶ Q // frame.ι ▷ K ≫ d = fst _ K ≫ frame.ι ≫ chosen a} := by
  apply Equiv.ofBijective (fun x ↦ ⟨family a x, family_frame a x⟩)
  have sq := prescribed_square frame.ι (point _ _ (frame.ι ≫ chosen a)) vertices
  constructor
  · intro x y h
    have e : family a x = family a y := congrArg Subtype.val h
    exact sq.hom_ext (by simpa only [Category.assoc] using uncurry_injective e)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rintro ⟨d, hd⟩
    have hh := (JointTetrahedron.restriction frame.ι (frame.ι ≫ chosen a) (curry d)).mpr
      (by rwa [uncurry_curry])
    refine ⟨sq.lift _ _ hh, Subtype.ext ?_⟩
    change family a (sq.lift _ _ hh) = d
    rw [family, full, sq.lift_fst, uncurry_curry]

theorem familyEquiv_val (x : K ⟶ space a) : (familyEquiv a K x).val = family a x := by rfl

/-- The displayed choice itself gives a point, also in families. -/
def center (K : SSet.{v}) : K ⟶ space a :=
  (familyEquiv a K).symm ⟨fst _ K ≫ chosen a, by rw [CartesianMonoidalCategory.whiskerRight_fst_assoc]⟩

theorem center_family (K : SSet.{v}) :
    family a (center a K) = fst _ K ≫ chosen a := by
  rw [← familyEquiv_val, center, Equiv.apply_symm_apply]

section Adjunction

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε)

local notation "A" => SSet.yonedaEquiv.symm α.simplex
local notation "F" => eHomWhiskerLeft SSet Y (f : X ⟶ Y)
local notation "O" => omega f g η ε α

/-- The two edge maps on which the constant and minimum squares are
built are the actual whiskerings of the unit and counit. -/
theorem spine :
    stdSimplex.δ 2 ≫ A = SSet.yonedaEquiv.symm η.edge ≫ eHomWhiskerRight SSet (show Y ⟶ X from g) X ∧
    stdSimplex.δ 0 ≫ A = SSet.yonedaEquiv.symm ε.edge ≫ eHomWhiskerLeft SSet Y (show Y ⟶ X from g) := by
  constructor
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, α.d₂, SSet.yonedaEquiv_symm_comp,
      Transpose.pre_edge g η]
    rfl
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, α.d₀, SSet.yonedaEquiv_symm_comp,
      Transpose.post_edge ε g]
    rfl

/-- After whiskering by f, the two halves of the free square are
precisely the 01 boundary prescribed by Normalized.Boundary. -/
theorem whiskered_side :
    triangle01 ≫ stdSimplex.δ 1 ▷ Δ[1] ≫ chosen A ≫ F =
      stdSimplex.σ 0 ≫ stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm ε.edge ∧
    triangle10 ≫ stdSimplex.δ 1 ▷ Δ[1] ≫ chosen A ≫ F = horn₃₂.ι₃ ≫ (O).diagram := by
  obtain ⟨h, k⟩ := side02 A
  have eq : stdSimplex.δ 1 ≫ horn₃₂.ι₃.{v} = stdSimplex.δ 2 ≫ horn₃₂.ι₁ := by
    rw [← cancel_mono (horn 3 2).ι, Category.assoc, Category.assoc, horn.ι_ι, horn.ι_ι]
    decide
  constructor
  · refine (Category.assoc _ _ _).symm.trans ?_
    rw [← Category.assoc, Category.assoc _ _ (chosen A), h, Category.assoc,
      Category.assoc, Transpose.postAlpha, ← Category.assoc (stdSimplex.δ 1), eq,
      Category.assoc, (omega_faces f g η ε α).2.2, ← stdSimplex.σ_comp_yonedaEquiv_symm]
    simp only [← Category.assoc]
    exact congrArg (· ≫ SSet.yonedaEquiv.symm ε.edge) (by decide)
  · simpa only [Category.assoc, Transpose.postAlpha] using congrArg (· ≫ F) k

/-- Equality on the whole square, with the parameter of δ left arbitrary. -/
theorem square (β : LeftFiller f g η ε) (D : Normalized.Prisms f g η ε α β K) :
    (stdSimplex.δ 2 ▷ Δ[1]) ▷ K ≫ D.val =
      fst _ K ≫ stdSimplex.δ 1 ▷ Δ[1] ≫ chosen A ≫ F := by
  obtain ⟨_, _, _, h₀, h₁, _⟩ := D.property
  obtain ⟨e₀, e₁⟩ := whiskered_side f g η ε α
  apply TrianglePrism.transpose.injective
  apply SimplicialSquareGluing.isPushout.hom_ext
  · rw [← transpose_pre, ← transpose_pre, ← comp_whiskerRight_assoc,
      h₁, CartesianMonoidalCategory.whiskerRight_fst_assoc, e₁]
  · rw [← transpose_pre, ← transpose_pre, ← comp_whiskerRight_assoc,
      h₀, CartesianMonoidalCategory.whiskerRight_fst_assoc, e₀]

end Adjunction

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Gamma
