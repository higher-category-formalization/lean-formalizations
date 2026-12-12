module

public import LeanFormalizations.Quasicategories.RepresentableColimitCocones
public import LeanFormalizations.Quasicategories.FixedSourceArrows
public import LeanFormalizations.Quasicategories.StandardCylinderPointJoin

/-!
# Comparisons from the two join mapping models to the cylinder fiber

Both comparisons use the actual join correspondence and precomposition
with its cylinder collapse. Thus both land in the same fixed-endpoint
fiber of the arrow simplicial set. See HTT §1.2.2 and Notation 1.2.7.2.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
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


/-- On a standard simplex the left mapping model returns the actual join map
in the undercategory coordinate of its strict vertex fiber. -/
theorem leftMappingSpaceHomEquiv_standard_val (x y : X _⦋0⦌) (n : ℕ)
    (f : (Δ[n] : SSet.{u}) ⟶ leftMappingSpace x y) :
    (leftMappingSpaceHomEquiv Δ[n] x y f).val =
      (SSet.yonedaEquiv (f ≫ pullback.fst
        (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))).right := by
  let K : SSet.{u} := Δ[0]
  let p : Under K := Under.mk (SSet.const x)
  let e := (simplicialJoinUnderLeftAdjunction K).homEquiv (Δ[n] : SSet.{u}) p
  let g : (Δ[n] : SSet.{u}) ⟶ (joinExtensionsArrow K ⋙ Arrow.leftFunc).obj p :=
    f ≫ pullback.fst (joinExtensionsProjection p.hom) (SSet.const y : K ⟶ X)
  let a := e.symm g
  change a.right = (SSet.yonedaEquiv g).right
  have he := simplicialJoinUnderLeft_homEquiv_app_right a (op ⦋n⦌)
    (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
  rw [show e a = g from e.apply_symm_apply g] at he
  have hv : g.app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) = SSet.yonedaEquiv g := by
    have h := SSet.yonedaEquiv_comp (𝟙 (Δ[n] : SSet.{u})) g
    rw [Category.id_comp] at h
    exact h.symm
  rw [hv, Equiv.symm_apply_apply] at he
  change (SSet.yonedaEquiv g).right =
    simplicialJoinBifunctor.map (𝟙 (K, (Δ[n] : SSet.{u}))) ≫ a.right at he
  exact (he.trans ((congrArg (fun h ↦ h ≫ a.right)
    (simplicialJoinBifunctor.map_id (K, (Δ[n] : SSet.{u})))).trans (Category.id_comp _))).symm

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

/-- The left and right comparisons send any two representatives of the
same edge to the same vertex of the strict cylinder fiber. -/
theorem left_right_cylinderComparison_vertex_eq (x y : X _⦋0⦌)
    (a : (leftMappingSpace x y) _⦋0⦌) (b : (rightMappingSpace x y) _⦋0⦌)
    (h : (leftMappingSpaceHomEquiv (Δ[0] : SSet.{u}) x y (SSet.yonedaEquiv.symm a)).val =
      (rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) x y (SSet.yonedaEquiv.symm b)).val) :
    (leftMappingSpaceToCylinderFiber x y).app (op ⦋0⦌) a =
      (rightMappingSpaceToCylinderFiber x y).app (op ⦋0⦌) b := by
  have c : cylinderToPrefixPointJoin.{u} 0 = cylinderToSuffixPointJoin.{u} 0 := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
    rw [cylinderToPrefixPointJoin_zero_comp_std, cylinderToSuffixPointJoin_zero_comp_std]
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
  apply (cylinderMappingFiberHomEquiv x y).injective
  apply Subtype.ext
  rw [leftMappingSpaceToCylinderFiber_computation, rightMappingSpaceToCylinderFiber_computation, h, c]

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

private noncomputable def pointUndercategoryJoinMap {T X : SSet.{u}} (x : X _⦋0⦌)
    (a : T ⟶ joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) :
    simplicialJoin Δ[0] T ⟶ X :=
  ((simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv T
    (Under.mk (SSet.const x))).symm a |>.right

private theorem pointUndercategoryJoinMap_source {T X : SSet.{u}} (x : X _⦋0⦌)
    (a : T ⟶ joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) :
    simplicialJoinInl Δ[0] T ≫ pointUndercategoryJoinMap x a = SSet.const x := by
  let e := (simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv T
    (Under.mk (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
  exact Under.w (e.symm a)

private theorem pointUndercategoryJoinMap_target {T X : SSet.{u}} (x : X _⦋0⦌)
    (a : T ⟶ joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) :
    simplicialJoinInr Δ[0] T ≫ pointUndercategoryJoinMap x a = a ≫ joinExtensionsProjection (SSet.const x) := by
  let e := (simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv T
    (Under.mk (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
  have h := simplicialJoinUnderLeft_homEquiv_projection (e.symm a)
  change e (e.symm a) ≫ joinExtensionsProjection (SSet.const x) = _ at h
  have ha : e (e.symm a) = a := e.apply_symm_apply a
  exact h.symm.trans (congrArg (· ≫ joinExtensionsProjection (SSet.const x)) ha)

private theorem pointUndercategoryJoinMap_naturality {T U X : SSet.{u}} (x : X _⦋0⦌)
    (i : U ⟶ T) (a : T ⟶ joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) :
    pointUndercategoryJoinMap x (i ≫ a) =
      ((simplicialJoinUnderLeft (Δ[0] : SSet.{u})).map i).right ≫ pointUndercategoryJoinMap x a := by
  let p : Under (Δ[0] : SSet.{u}) := Under.mk (SSet.const x)
  let a' : T ⟶ (joinExtensionsArrow Δ[0] ⋙ Arrow.leftFunc).obj p := a
  exact congrArg Under.Hom.right
    ((simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv_naturality_left_symm i a')

private def pointUndercategoryCylinderFamily {X : SSet.{u}} (x : X _⦋0⦌) (n : ℕ)
    (a : (Δ[n] : SSet.{u}) ⟶ joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) :
    (Δ[n] : SSet.{u}) ⟶ fixedSourceArrows x :=
  (fixedSourceArrowsHomEquiv x).symm
    ⟨cylinderToPrefixPointJoin n ≫ pointUndercategoryJoinMap x a, by
      rw [← Category.assoc, (cylinderToPrefixPointJoin_endpoints n).1, Category.assoc,
        pointUndercategoryJoinMap_source, SSet.comp_const]⟩

private theorem pointUndercategoryCylinderFamily_computation {X : SSet.{u}} (x : X _⦋0⦌) (n : ℕ)
    (a : (Δ[n] : SSet.{u}) ⟶ joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) :
    (fixedSourceArrowsHomEquiv x (pointUndercategoryCylinderFamily x n a)).val =
      cylinderToPrefixPointJoin n ≫ pointUndercategoryJoinMap x a := by
  rw [pointUndercategoryCylinderFamily, Equiv.apply_symm_apply]

private theorem pointUndercategoryCylinderFamily_naturality {X : SSet.{u}} (x : X _⦋0⦌)
    {m n : ℕ} (i : ⦋m⦌ ⟶ ⦋n⦌)
    (a : (Δ[n] : SSet.{u}) ⟶ joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) :
    pointUndercategoryCylinderFamily x m (SSet.stdSimplex.map i ≫ a) =
      SSet.stdSimplex.map i ≫ pointUndercategoryCylinderFamily x n a := by
  apply (fixedSourceArrowsHomEquiv x).injective
  apply Subtype.ext
  rw [fixedSourceArrowsHomEquiv_naturality, pointUndercategoryCylinderFamily_computation,
    pointUndercategoryCylinderFamily_computation]
  rw [pointUndercategoryJoinMap_naturality, ← Category.assoc, cylinderToPrefixPointJoin_naturality,
    Category.assoc]
  rfl

/-- The point undercategory maps to the actual fixed-source arrow simplicial set. -/
def pointUndercategoryToFixedSourceArrows {X : SSet.{u}} (x : X _⦋0⦌) :
    joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⟶ fixedSourceArrows x :=
  comparisonOfSimplexMaps (pointUndercategoryCylinderFamily x) (pointUndercategoryCylinderFamily_naturality x)

/-- On a standard simplex, the comparison is precomposition of the actual join map by the collapse. -/
theorem pointUndercategoryToFixedSourceArrows_computation {X : SSet.{u}} (x : X _⦋0⦌) {n : ℕ}
    (a : (Δ[n] : SSet.{u}) ⟶ joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) :
    (fixedSourceArrowsHomEquiv x (a ≫ pointUndercategoryToFixedSourceArrows x)).val =
      cylinderToPrefixPointJoin n ≫
        (((simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv (Δ[n] : SSet.{u})
          (Under.mk (SSet.const x))).symm a).right := by
  rw [pointUndercategoryToFixedSourceArrows, comp_comparisonOfSimplexMaps,
    pointUndercategoryCylinderFamily_computation]
  rfl

/-- The comparison preserves the actual projection to the varying target. -/
theorem pointUndercategoryToFixedSourceArrows_target {X : SSet.{u}} (x : X _⦋0⦌) :
    pointUndercategoryToFixedSourceArrows x ≫ fixedSourceArrowsTarget x =
      joinExtensionsProjection (SSet.const x) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  let f := SSet.yonedaEquiv.symm a
  have h : (f ≫ pointUndercategoryToFixedSourceArrows x) ≫ fixedSourceArrowsTarget x =
      f ≫ joinExtensionsProjection (SSet.const x) := by
    rw [← fixedSourceArrowsHomEquiv_target, pointUndercategoryToFixedSourceArrows,
      comp_comparisonOfSimplexMaps, pointUndercategoryCylinderFamily_computation,
      ← Category.assoc, (cylinderToPrefixPointJoin_endpoints n).2]
    exact pointUndercategoryJoinMap_target x f
  simpa only [Category.assoc, SSet.yonedaEquiv_comp, f, Equiv.apply_symm_apply] using
    congrArg SSet.yonedaEquiv h

private theorem fixedSourceTargetFiber_pullback {X : SSet.{u}} (x y : X _⦋0⦌) :
    IsPullback
      (pullback.fst (fixedSourceArrowsTarget x) (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) ≫
        fixedSourceArrowsInclusion x)
      (pullback.snd (fixedSourceArrowsTarget x) (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
      (arrowEndpoints X) (SSet.const (Y := X ⊗ X) (x, y)) := by
  let p : (Δ[0] : SSet.{u}) ⟶ X := SSet.const y
  let j : X ⟶ X ⊗ X := CartesianMonoidalCategory.lift (SSet.const x) (𝟙 X)
  have hconst : p ≫ j = SSet.const (Y := X ⊗ X) (x, y) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, show j ≫ CartesianMonoidalCategory.fst X X = SSet.const x from
        CartesianMonoidalCategory.lift_fst _ _, SSet.comp_const]
      rfl
    · rw [Category.assoc, show j ≫ CartesianMonoidalCategory.snd X X = 𝟙 X from
        CartesianMonoidalCategory.lift_snd _ _, Category.comp_id]
      rfl
  have h := (IsPullback.of_hasPullback (fixedSourceArrowsTarget x) p).paste_horiz
    (isPullback_fixedSourceArrowsTarget x)
  change IsPullback _ _ (arrowEndpoints X) (p ≫ j) at h
  rw [hconst] at h
  exact h

/-- The strict target fiber of the fixed-source arrow family is the actual cylinder fiber. -/
def fixedSourceTargetFiberIso {X : SSet.{u}} (x y : X _⦋0⦌) :
    pullback (fixedSourceArrowsTarget x) (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) ≅ cylinderMappingFiber x y :=
  (fixedSourceTargetFiber_pullback x y).isoPullback

/-- A probe of the strict target fiber represents the same cylinder after
passing through the canonical isomorphism or projecting to fixed-source arrows. -/
theorem fixedSourceTargetFiberIso_computation {T X : SSet.{u}} (x y : X _⦋0⦌)
    (a : T ⟶ pullback (fixedSourceArrowsTarget x) (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) :
    (cylinderMappingFiberHomEquiv x y (a ≫ (fixedSourceTargetFiberIso x y).hom)).val =
      (fixedSourceArrowsHomEquiv x
        (a ≫ pullback.fst (fixedSourceArrowsTarget x) (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))).val := by
  let j : cylinderMappingFiber x y ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
    pullback.fst (arrowEndpoints X) (SSet.const (Y := X ⊗ X) (x, y) : (Δ[0] : SSet.{u}) ⟶ X ⊗ X)
  let p := pullback.fst (fixedSourceArrowsTarget x) (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)
  have h : (fixedSourceTargetFiberIso x y).hom ≫ j = p ≫ fixedSourceArrowsInclusion x :=
    (fixedSourceTargetFiber_pullback x y).isoPullback_hom_fst
  rw [cylinderMappingFiberHomEquiv_uncurry, fixedSourceArrowsHomEquiv_uncurry]
  change MonoidalClosed.uncurry ((a ≫ (fixedSourceTargetFiberIso x y).hom) ≫ j) =
    MonoidalClosed.uncurry ((a ≫ p) ≫ fixedSourceArrowsInclusion x)
  rw [Category.assoc, Category.assoc, h]

/-- The comparison over the ambient simplicial set induces a map on strict target fibers. -/
@[expose]
def pointUndercategoryToFixedSourceArrowsFiber {X : SSet.{u}} (x y : X _⦋0⦌) :
    leftMappingSpace x y ⟶ pullback (fixedSourceArrowsTarget x) (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) := by
  let q := joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
  let p : (Δ[0] : SSet.{u}) ⟶ X := SSet.const y
  change pullback q p ⟶ pullback (fixedSourceArrowsTarget x) p
  exact pullback.lift (pullback.fst q p ≫ pointUndercategoryToFixedSourceArrows x)
    (pullback.snd q p) (by
      rw [Category.assoc, pointUndercategoryToFixedSourceArrows_target, pullback.condition])

private theorem leftMappingSpaceHomEquiv_val {T X : SSet.{u}} (x y : X _⦋0⦌)
    (f : T ⟶ leftMappingSpace x y) :
    (leftMappingSpaceHomEquiv T x y f).val = pointUndercategoryJoinMap x
      (f ≫ pullback.fst (joinExtensionsProjection (SSet.const x)) (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) := rfl

/-- On each strict target fiber, the over-base comparison gives the actual left mapping comparison. -/
theorem pointUndercategoryToFixedSourceArrowsFiber_comp_iso {X : SSet.{u}} (x y : X _⦋0⦌) :
    pointUndercategoryToFixedSourceArrowsFiber x y ≫ (fixedSourceTargetFiberIso x y).hom =
      leftMappingSpaceToCylinderFiber x y := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  let f := SSet.yonedaEquiv.symm a
  have h : f ≫ pointUndercategoryToFixedSourceArrowsFiber x y ≫ (fixedSourceTargetFiberIso x y).hom =
      f ≫ leftMappingSpaceToCylinderFiber x y := by
    apply (cylinderMappingFiberHomEquiv x y).injective
    apply Subtype.ext
    rw [← Category.assoc, fixedSourceTargetFiberIso_computation, Category.assoc]
    let q := joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
    let p : (Δ[0] : SSet.{u}) ⟶ X := SSet.const y
    let pr : leftMappingSpace x y ⟶ joinExtensions (SSet.const x) := pullback.fst q p
    have hfst : pointUndercategoryToFixedSourceArrowsFiber x y ≫ pullback.fst
        (fixedSourceArrowsTarget x) p = pr ≫ pointUndercategoryToFixedSourceArrows x :=
      pullback.lift_fst _ _ _
    rw [hfst, ← Category.assoc f, pointUndercategoryToFixedSourceArrows,
      comp_comparisonOfSimplexMaps, pointUndercategoryCylinderFamily_computation,
      leftMappingSpaceToCylinderFiber_computation, leftMappingSpaceHomEquiv_val]
  simpa only [SSet.yonedaEquiv_comp, f, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv h

end

end LeanFormalizations.Quasicategories
