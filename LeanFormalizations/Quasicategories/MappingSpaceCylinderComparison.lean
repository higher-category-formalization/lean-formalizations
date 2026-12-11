module

public import LeanFormalizations.Quasicategories.RepresentableColimitCocones
public import LeanFormalizations.Quasicategories.StandardCylinderPointJoin

/-!
# Comparisons from the two join mapping models to the cylinder fiber

Both comparisons use the actual join correspondence and precomposition
with its cylinder collapse. Thus both land in the same fixed-endpoint
fiber of the arrow simplicial set. See HTT §1.2.2 and Notation 1.2.7.2.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {X : SSet.{u}}

/-- Maps into the actual left mapping space are maps out of the join with
the point on the left, with both constant restrictions specified. -/
def leftMappingSpaceHomEquiv (T : SSet.{u}) (x y : X _⦋0⦌) :
    (T ⟶ leftMappingSpace x y) ≃
      { f : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ X //
        simplicialJoinInl Δ[0] T ≫ f = SSet.const x ∧
        simplicialJoinInr Δ[0] T ≫ f = SSet.const y } := by
  let p : Under (Δ[0] : SSet.{u}) := Under.mk (SSet.const x)
  let e := (simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv T p
  have projection (a : (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj T ⟶ p) :
      e a ≫ joinExtensionsProjection p.hom = simplicialJoinInr Δ[0] T ≫ a.right :=
    simplicialJoinUnderLeft_homEquiv_projection a
  refine (homFiberAtVertexEquiv (joinExtensionsProjection p.hom) y).trans ?_
  refine
    { toFun := ?_
      invFun := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    let a := e.symm f.val
    have hy : e a ≫ joinExtensionsProjection p.hom = SSet.const y :=
      (congrArg (fun g ↦ g ≫ joinExtensionsProjection p.hom)
        (e.apply_symm_apply f.val)).trans f.property
    exact ⟨a.right, Under.w a, (projection a).symm.trans hy⟩
  · intro f
    let a : (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj T ⟶ p :=
      Under.homMk f.val f.property.1
    exact ⟨e a, (projection a).trans f.property.2⟩
  · intro f
    apply Subtype.ext
    let a := e.symm f.val
    let b : (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj T ⟶ p :=
      Under.homMk a.right (Under.w a)
    change e b = f.val
    have hb : b = a := Under.UnderMorphism.ext rfl
    exact (congrArg e hb).trans (e.apply_symm_apply f.val)
  · intro f
    apply Subtype.ext
    change (e.symm (e (Under.homMk f.val f.property.1))).right = f.val
    rw [e.symm_apply_apply]
    rfl

/-- Restricting a test simplicial set precomposes the actual map out of the left join. -/
theorem leftMappingSpaceHomEquiv_naturality {T U : SSet.{u}} (x y : X _⦋0⦌)
    (k : U ⟶ T) (f : T ⟶ leftMappingSpace x y) :
    (leftMappingSpaceHomEquiv U x y (k ≫ f)).val =
      ((simplicialJoinUnderLeft (Δ[0] : SSet.{u})).map k).right ≫
        (leftMappingSpaceHomEquiv T x y f).val := by
  let p : Under (Δ[0] : SSet.{u}) := Under.mk (SSet.const x)
  let adj := simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})
  let proj : leftMappingSpace x y ⟶ (joinExtensionsArrow Δ[0] ⋙ Arrow.leftFunc).obj p :=
    pullback.fst (joinExtensionsProjection p.hom) (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)
  change ((adj.homEquiv U p).symm ((k ≫ f) ≫ proj)).right =
    ((simplicialJoinUnderLeft (Δ[0] : SSet.{u})).map k).right ≫
      ((adj.homEquiv T p).symm (f ≫ proj)).right
  rw [Category.assoc]
  exact congrArg Under.Hom.right (adj.homEquiv_naturality_left_symm k (f ≫ proj))

private def comparisonOfSimplexMaps {A B : SSet.{u}}
    (F : ∀ n : ℕ, ((Δ[n] : SSet.{u}) ⟶ A) → ((Δ[n] : SSet.{u}) ⟶ B))
    (hF : ∀ {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) (f : (Δ[n] : SSet.{u}) ⟶ A),
      F m (SSet.stdSimplex.map k ≫ f) = SSet.stdSimplex.map k ≫ F n f) : A ⟶ B where
  app n := ↾fun u ↦ SSet.yonedaEquiv (F n.unop.len (SSet.yonedaEquiv.symm u))
  naturality d e k := by
    obtain ⟨⟨n⟩⟩ := d
    obtain ⟨⟨m⟩⟩ := e
    apply ConcreteCategory.hom_ext
    intro u
    change SSet.yonedaEquiv (F m (SSet.yonedaEquiv.symm (A.map k u))) =
      B.map k (SSet.yonedaEquiv (F n (SSet.yonedaEquiv.symm u)))
    calc
      _ = SSet.yonedaEquiv (F m (SSet.stdSimplex.map k.unop ≫ SSet.yonedaEquiv.symm u)) := by
        exact congrArg (fun f ↦ SSet.yonedaEquiv (F m f))
          (SSet.yonedaEquiv_symm_naturality_left k.unop u).symm
      _ = SSet.yonedaEquiv (SSet.stdSimplex.map k.unop ≫ F n (SSet.yonedaEquiv.symm u)) :=
        congrArg SSet.yonedaEquiv (hF k.unop (SSet.yonedaEquiv.symm u))
      _ = _ := (SSet.yonedaEquiv_naturality k.unop _).symm

private theorem comp_comparisonOfSimplexMaps {A B : SSet.{u}}
    (F : ∀ n : ℕ, ((Δ[n] : SSet.{u}) ⟶ A) → ((Δ[n] : SSet.{u}) ⟶ B))
    (hF : ∀ {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) (f : (Δ[n] : SSet.{u}) ⟶ A),
      F m (SSet.stdSimplex.map k ≫ f) = SSet.stdSimplex.map k ≫ F n f)
    {n : ℕ} (f : (Δ[n] : SSet.{u}) ⟶ A) :
    f ≫ comparisonOfSimplexMaps F hF = F n f := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv (F n (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f))) = _
  rw [Equiv.symm_apply_apply]

private def rightCylinderSimplex (x y : X _⦋0⦌) (n : ℕ)
    (f : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) :
    { d : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ X //
      leftCylinderEndpoint 0 Δ[n] ≫ d = SSet.const x ∧
      leftCylinderEndpoint 1 Δ[n] ≫ d = SSet.const y } := by
  let a := rightMappingSpaceHomEquiv Δ[n] x y f
  refine ⟨cylinderToSuffixPointJoin n ≫ a.val, ?_, ?_⟩
  · rw [← Category.assoc, (cylinderToSuffixPointJoin_endpoints n).1]
    exact a.property.1
  · rw [← Category.assoc, (cylinderToSuffixPointJoin_endpoints n).2, Category.assoc, a.property.2,
      SSet.comp_const]

private def leftCylinderSimplex (x y : X _⦋0⦌) (n : ℕ)
    (f : (Δ[n] : SSet.{u}) ⟶ leftMappingSpace x y) :
    { d : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ X //
      leftCylinderEndpoint 0 Δ[n] ≫ d = SSet.const x ∧
      leftCylinderEndpoint 1 Δ[n] ≫ d = SSet.const y } := by
  let a := leftMappingSpaceHomEquiv Δ[n] x y f
  refine ⟨cylinderToPrefixPointJoin n ≫ a.val, ?_, ?_⟩
  · rw [← Category.assoc, (cylinderToPrefixPointJoin_endpoints n).1, Category.assoc, a.property.1,
      SSet.comp_const]
  · rw [← Category.assoc, (cylinderToPrefixPointJoin_endpoints n).2]
    exact a.property.2

private def rightCylinderFamily (x y : X _⦋0⦌) (n : ℕ)
    (f : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) : (Δ[n] : SSet.{u}) ⟶ cylinderMappingFiber x y :=
  (cylinderMappingFiberHomEquiv x y).symm (rightCylinderSimplex x y n f)

private def leftCylinderFamily (x y : X _⦋0⦌) (n : ℕ)
    (f : (Δ[n] : SSet.{u}) ⟶ leftMappingSpace x y) : (Δ[n] : SSet.{u}) ⟶ cylinderMappingFiber x y :=
  (cylinderMappingFiberHomEquiv x y).symm (leftCylinderSimplex x y n f)

private theorem rightCylinderFamily_naturality (x y : X _⦋0⦌)
    {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) (f : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) :
    rightCylinderFamily x y m (SSet.stdSimplex.map k ≫ f) =
      SSet.stdSimplex.map k ≫ rightCylinderFamily x y n f := by
  apply (cylinderMappingFiberHomEquiv x y).injective
  apply Subtype.ext
  rw [cylinderMappingFiberHomEquiv_naturality]
  simp only [rightCylinderFamily, Equiv.apply_symm_apply]
  change cylinderToSuffixPointJoin m ≫ (rightMappingSpaceHomEquiv Δ[m] x y
      (SSet.stdSimplex.map k ≫ f)).val =
    ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map k) ≫
      cylinderToSuffixPointJoin n ≫ (rightMappingSpaceHomEquiv Δ[n] x y f).val
  rw [rightMappingSpaceHomEquiv_naturality, ← Category.assoc, cylinderToSuffixPointJoin_naturality,
    Category.assoc]
  rfl

private theorem leftCylinderFamily_naturality (x y : X _⦋0⦌)
    {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) (f : (Δ[n] : SSet.{u}) ⟶ leftMappingSpace x y) :
    leftCylinderFamily x y m (SSet.stdSimplex.map k ≫ f) =
      SSet.stdSimplex.map k ≫ leftCylinderFamily x y n f := by
  apply (cylinderMappingFiberHomEquiv x y).injective
  apply Subtype.ext
  rw [cylinderMappingFiberHomEquiv_naturality]
  simp only [leftCylinderFamily, Equiv.apply_symm_apply]
  change cylinderToPrefixPointJoin m ≫ (leftMappingSpaceHomEquiv Δ[m] x y
      (SSet.stdSimplex.map k ≫ f)).val =
    ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map k) ≫
      cylinderToPrefixPointJoin n ≫ (leftMappingSpaceHomEquiv Δ[n] x y f).val
  rw [leftMappingSpaceHomEquiv_naturality, ← Category.assoc, cylinderToPrefixPointJoin_naturality,
    Category.assoc]
  rfl

/-- The actual right mapping simplicial set maps into the strict cylinder fiber. -/
def rightMappingSpaceToCylinderFiber (x y : X _⦋0⦌) : rightMappingSpace x y ⟶ cylinderMappingFiber x y :=
  comparisonOfSimplexMaps (rightCylinderFamily x y) (rightCylinderFamily_naturality x y)

/-- The actual left mapping simplicial set maps into the same strict cylinder fiber. -/
def leftMappingSpaceToCylinderFiber (x y : X _⦋0⦌) : leftMappingSpace x y ⟶ cylinderMappingFiber x y :=
  comparisonOfSimplexMaps (leftCylinderFamily x y) (leftCylinderFamily_naturality x y)

/-- On an actual right mapping simplex the comparison is precomposition by the suffix collapse. -/
theorem rightMappingSpaceToCylinderFiber_computation (x y : X _⦋0⦌)
    {n : ℕ} (f : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) :
    (cylinderMappingFiberHomEquiv x y (f ≫ rightMappingSpaceToCylinderFiber x y)).val =
      cylinderToSuffixPointJoin n ≫ (rightMappingSpaceHomEquiv Δ[n] x y f).val := by
  rw [rightMappingSpaceToCylinderFiber, comp_comparisonOfSimplexMaps, rightCylinderFamily,
    Equiv.apply_symm_apply]
  rfl

/-- On an actual left mapping simplex the comparison is precomposition by the prefix collapse. -/
theorem leftMappingSpaceToCylinderFiber_computation (x y : X _⦋0⦌)
    {n : ℕ} (f : (Δ[n] : SSet.{u}) ⟶ leftMappingSpace x y) :
    (cylinderMappingFiberHomEquiv x y (f ≫ leftMappingSpaceToCylinderFiber x y)).val =
      cylinderToPrefixPointJoin n ≫ (leftMappingSpaceHomEquiv Δ[n] x y f).val := by
  rw [leftMappingSpaceToCylinderFiber, comp_comparisonOfSimplexMaps, leftCylinderFamily,
    Equiv.apply_symm_apply]
  rfl

/-- The actual right comparison is a simplicial inclusion (HTT Remark 1.2.2.5). -/
theorem mono_rightMappingSpaceToCylinderFiber (x y : X _⦋0⦌) :
    Mono (rightMappingSpaceToCylinderFiber x y) := by
  apply (NatTrans.mono_iff_mono_app _).2
  rintro ⟨⟨n⟩⟩
  apply (mono_iff_injective _).2
  intro a b h
  let f := SSet.yonedaEquiv.symm a
  let g := SSet.yonedaEquiv.symm b
  have hc : f ≫ rightMappingSpaceToCylinderFiber x y = g ≫ rightMappingSpaceToCylinderFiber x y := by
    apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, f, g, Equiv.apply_symm_apply] using h
  have he := congrArg (fun k ↦ (cylinderMappingFiberHomEquiv x y k).val) hc
  rw [rightMappingSpaceToCylinderFiber_computation, rightMappingSpaceToCylinderFiber_computation] at he
  let : IsSplitEpi (cylinderToSuffixPointJoin.{u} n) := isSplitEpi_cylinderToSuffixPointJoin n
  exact SSet.yonedaEquiv.symm.injective ((rightMappingSpaceHomEquiv Δ[n] x y).injective
    (Subtype.ext ((cancel_epi _).1 he)))

/-- The actual left comparison is a simplicial inclusion (HTT Remark 1.2.2.5). -/
theorem mono_leftMappingSpaceToCylinderFiber (x y : X _⦋0⦌) :
    Mono (leftMappingSpaceToCylinderFiber x y) := by
  apply (NatTrans.mono_iff_mono_app _).2
  rintro ⟨⟨n⟩⟩
  apply (mono_iff_injective _).2
  intro a b h
  let f := SSet.yonedaEquiv.symm a
  let g := SSet.yonedaEquiv.symm b
  have hc : f ≫ leftMappingSpaceToCylinderFiber x y = g ≫ leftMappingSpaceToCylinderFiber x y := by
    apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, f, g, Equiv.apply_symm_apply] using h
  have he := congrArg (fun k ↦ (cylinderMappingFiberHomEquiv x y k).val) hc
  rw [leftMappingSpaceToCylinderFiber_computation, leftMappingSpaceToCylinderFiber_computation] at he
  let : IsSplitEpi (cylinderToPrefixPointJoin.{u} n) := isSplitEpi_cylinderToPrefixPointJoin n
  exact SSet.yonedaEquiv.symm.injective ((leftMappingSpaceHomEquiv Δ[n] x y).injective
    (Subtype.ext ((cancel_epi _).1 he)))

end

end LeanFormalizations.Quasicategories
