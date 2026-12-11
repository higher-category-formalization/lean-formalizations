module

public import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
public import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
public import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct

/-!
# Fiberwise based loops of pointed fibrations

The relative internal-hom comparison restricts paths to their two ordered
endpoints and to the base. Pulling it back along a section with constant
base paths produces the actual fibration of based loops, with the same
variance as the original left or right fibration. The relative
internal-hom comparison is Lurie, *Higher Topos Theory*, Corollary 2.1.2.9,
using Corollary 2.1.2.7. For the application to pointed mapping spaces, see
*Higher Algebra*, Remark 1.1.2.8.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite MorphismProperty
open CartesianMonoidalCategory (snd)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

noncomputable section

private abbrev loopComparison {E B : SSet.{u}} (p : E ⟶ B) :=
  Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom endpointInclusion.{u} p

private def cotensorConstant {T K B : SSet.{u}} (f : T ⟶ B) : T ⟶ (ihom K).obj B :=
  curry (snd K T ≫ f)

private theorem cotensorConstant_ihom_map {T K E B : SSet.{u}} (f : T ⟶ E) (p : E ⟶ B) :
    cotensorConstant (K := K) f ≫ (ihom K).map p = cotensorConstant (K := K) (f ≫ p) := by
  rw [cotensorConstant, cotensorConstant, ← curry_natural_right, Category.assoc]

private theorem cotensorConstant_pre {T K L B : SSet.{u}} (i : K ⟶ L) (f : T ⟶ B) :
    cotensorConstant (K := L) f ≫ (MonoidalClosed.pre i).app B =
      cotensorConstant (K := K) f := by
  apply uncurry_injective
  rw [MonoidalClosed.uncurry_pre_app, cotensorConstant, cotensorConstant, uncurry_curry, uncurry_curry,
    CartesianMonoidalCategory.whiskerRight_snd_assoc]

private theorem comp_cotensorConstant {T U K B : SSet.{u}} (i : T ⟶ U) (f : U ⟶ B) :
    i ≫ cotensorConstant (K := K) f = cotensorConstant (K := K) (i ≫ f) := by
  rw [cotensorConstant, cotensorConstant, ← curry_natural_left,
    CartesianMonoidalCategory.whiskerLeft_snd_assoc]

private def basedLoopBoundary {E B : SSet.{u}} {p : E ⟶ B}
    (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) : B ⟶ (loopComparison p).pt :=
  (loopComparison p).isPullback.lift
    (cotensorConstant (K := endpointPair.{u}) s)
    (cotensorConstant (K := Δ[1]) (𝟙 B))
    (by
      change cotensorConstant (K := endpointPair.{u}) s ≫ (ihom endpointPair.{u}).map p =
        cotensorConstant (K := Δ[1]) (𝟙 B) ≫ (MonoidalClosed.pre endpointInclusion.{u}).app B
      rw [cotensorConstant_ihom_map, hs, cotensorConstant_pre])

private theorem basedLoopBoundary_fst {E B : SSet.{u}} {p : E ⟶ B}
    (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) :
    basedLoopBoundary s hs ≫ (loopComparison p).fst = cotensorConstant (K := endpointPair.{u}) s :=
  (loopComparison p).isPullback.lift_fst _ _ _

private theorem basedLoopBoundary_snd {E B : SSet.{u}} {p : E ⟶ B}
    (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) :
    basedLoopBoundary s hs ≫ (loopComparison p).snd = cotensorConstant (K := Δ[1]) (𝟙 B) :=
  (loopComparison p).isPullback.lift_snd _ _ _

/-- The actual simplicial set of fiberwise loops with both endpoints at the
supplied section. -/
def fiberwiseBasedLoops {E B : SSet.{u}} {p : E ⟶ B} (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) : SSet.{u} :=
  pullback (loopComparison p).π (basedLoopBoundary s hs)

/-- Forget the vertical loop and retain its base simplex. -/
def fiberwiseBasedLoopsProjection {E B : SSet.{u}} {p : E ⟶ B} (s : B ⟶ E)
    (hs : s ≫ p = 𝟙 B) : fiberwiseBasedLoops s hs ⟶ B :=
  pullback.snd (loopComparison p).π (basedLoopBoundary s hs)

/-- Retain the underlying path in the original total space. -/
def fiberwiseBasedLoopsPath {E B : SSet.{u}} {p : E ⟶ B} (s : B ⟶ E)
    (hs : s ≫ p = 𝟙 B) : fiberwiseBasedLoops s hs ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
  pullback.fst (loopComparison p).π (basedLoopBoundary s hs)

/-- A left fibration with a specified section gives a left fibration of
fiberwise based loops over the same base. -/
theorem leftFibrations_fiberwiseBasedLoopsProjection {E B : SSet.{u}} {p : E ⟶ B}
    (hp : leftFibrations p) (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) :
    leftFibrations (fiberwiseBasedLoopsProjection s hs) :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback (loopComparison p).π (basedLoopBoundary s hs))
    (leftFibrations_internalHomComparison hp (loopComparison p))

/-- A right fibration with a specified section gives a right fibration of
fiberwise based loops over the same base. -/
theorem rightFibrations_fiberwiseBasedLoopsProjection {E B : SSet.{u}} {p : E ⟶ B}
    (hp : rightFibrations p) (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) :
    rightFibrations (fiberwiseBasedLoopsProjection s hs) :=
  rightFibrations.of_isPullback (IsPullback.of_hasPullback (loopComparison p).π (basedLoopBoundary s hs))
    (rightFibrations_internalHomComparison hp (loopComparison p))

set_option backward.isDefEq.respectTransparency false in
private theorem loopComparison_condition_iff {T E B : SSet.{u}} {p : E ⟶ B}
    (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) (g : T ⟶ B) (h : T ⟶ (ihom (Δ[1] : SSet.{u})).obj E) :
    h ≫ (loopComparison p).π = g ≫ basedLoopBoundary s hs ↔
      uncurry h ≫ p = snd (Δ[1] : SSet.{u}) T ≫ g ∧
      leftCylinderEndpoint 0 T ≫ uncurry h = g ≫ s ∧
      leftCylinderEndpoint 1 T ≫ uncurry h = g ≫ s := by
  let q := loopComparison p
  let a := basedLoopBoundary s hs
  have h₀ : (h ≫ q.π) ≫ q.fst = h ≫ (MonoidalClosed.pre endpointInclusion).app E :=
    (Category.assoc _ _ _).trans (congrArg (h ≫ ·) q.π_fst)
  have h₁ : (h ≫ q.π) ≫ q.snd = h ≫ (ihom (Δ[1] : SSet.{u})).map p :=
    (Category.assoc _ _ _).trans (congrArg (h ≫ ·) q.π_snd)
  have ha₀ : (g ≫ a) ≫ q.fst = cotensorConstant (K := endpointPair) (g ≫ s) :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (basedLoopBoundary_fst s hs)).trans
      (comp_cotensorConstant g s))
  have ha₁ : (g ≫ a) ≫ q.snd = cotensorConstant (K := Δ[1]) g :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (basedLoopBoundary_snd s hs)).trans
      ((comp_cotensorConstant g (𝟙 B)).trans (congrArg cotensorConstant (Category.comp_id g))))
  have boundary : h ≫ (MonoidalClosed.pre endpointInclusion).app E =
      cotensorConstant (K := endpointPair) (g ≫ s) ↔
      leftCylinderEndpoint 0 T ≫ uncurry h = g ≫ s ∧
        leftCylinderEndpoint 1 T ≫ uncurry h = g ≫ s := by
    rw [← uncurry_injective.eq_iff, uncurry_pre_app, cotensorConstant, uncurry_curry]
    constructor
    · intro hF
      refine ⟨?_, ?_⟩
      · have eq := congrArg (discreteEndpoint false T ≫ ·) hF
        simpa only [← Category.assoc, discreteEndpoint_whisker_endpointInclusion, Bool.false_eq_true,
          ite_false, discreteEndpoint_snd, Category.id_comp] using eq
      · have eq := congrArg (discreteEndpoint true T ≫ ·) hF
        simpa only [← Category.assoc, discreteEndpoint_whisker_endpointInclusion, ite_true,
          discreteEndpoint_snd, Category.id_comp] using eq
    · rintro ⟨hx, hy⟩
      apply discreteEndpoint_hom_ext
      · rw [← Category.assoc, discreteEndpoint_whisker_endpointInclusion, ← Category.assoc]
        change leftCylinderEndpoint 0 T ≫ uncurry h =
          (discreteEndpoint false T ≫ snd endpointPair T) ≫ (g ≫ s)
        rwa [discreteEndpoint_snd, Category.id_comp]
      · rw [← Category.assoc, discreteEndpoint_whisker_endpointInclusion, ← Category.assoc]
        change leftCylinderEndpoint 1 T ≫ uncurry h =
          (discreteEndpoint true T ≫ snd endpointPair T) ≫ (g ≫ s)
        rwa [discreteEndpoint_snd, Category.id_comp]
  have base : h ≫ (ihom (Δ[1] : SSet.{u})).map p = cotensorConstant (K := Δ[1]) g ↔
      uncurry h ≫ p = snd (Δ[1] : SSet.{u}) T ≫ g := by
    rw [← uncurry_injective.eq_iff, uncurry_natural_right, cotensorConstant, uncurry_curry]
  constructor
  · intro hEq
    have hF := congrArg (· ≫ q.fst) hEq
    have hS := congrArg (· ≫ q.snd) hEq
    exact ⟨base.1 (h₁.symm.trans (hS.trans ha₁)), boundary.1 (h₀.symm.trans (hF.trans ha₀))⟩
  · rintro ⟨hS, hF⟩
    apply q.hom_ext
    · exact h₀.trans ((boundary.2 hF).trans ha₀.symm)
    · exact h₁.trans ((base.2 hS).trans ha₁.symm)

set_option backward.isDefEq.respectTransparency false in
/-- A test map over the prescribed base corresponds to an actual vertical
cylinder with both endpoints equal to the section over that base. -/
def fiberwiseBasedLoopsHomEquiv {T E B : SSet.{u}} {p : E ⟶ B}
    (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) (g : T ⟶ B) :
    {h : T ⟶ fiberwiseBasedLoops s hs // h ≫ fiberwiseBasedLoopsProjection s hs = g} ≃
      {f : (Δ[1] : SSet.{u}) ⊗ T ⟶ E //
        f ≫ p = snd (Δ[1] : SSet.{u}) T ≫ g ∧
        leftCylinderEndpoint 0 T ≫ f = g ≫ s ∧ leftCylinderEndpoint 1 T ≫ f = g ≫ s} := by
  let q := loopComparison p
  let a := basedLoopBoundary s hs
  let toPathEquiv : {h : T ⟶ fiberwiseBasedLoops s hs // h ≫ fiberwiseBasedLoopsProjection s hs = g} ≃
      {h : T ⟶ (ihom (Δ[1] : SSet.{u})).obj E // h ≫ q.π = g ≫ a} :=
    { toFun := fun h ↦ ⟨h.val ≫ pullback.fst q.π a, by
        calc
          _ = h.val ≫ pullback.snd q.π a ≫ a := by rw [Category.assoc, pullback.condition]
          _ = (h.val ≫ pullback.snd q.π a) ≫ a := (Category.assoc _ _ _).symm
          _ = _ := congrArg (· ≫ a) h.property⟩
      invFun := fun h ↦ ⟨pullback.lift h.val g h.property, pullback.lift_snd _ _ _⟩
      left_inv := fun h ↦ Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _)
        ((pullback.lift_snd _ _ _).trans h.property.symm))
      right_inv := fun h ↦ Subtype.ext (pullback.lift_fst _ _ _) }
  let fromCurry : (T ⟶ (ihom (Δ[1] : SSet.{u})).obj E) ≃ ((Δ[1] : SSet.{u}) ⊗ T ⟶ E) :=
    { toFun := uncurry, invFun := curry, left_inv := curry_uncurry, right_inv := uncurry_curry }
  exact toPathEquiv.trans (fromCurry.subtypeEquiv (loopComparison_condition_iff s hs g))

private def fiberSectionPoint {E B : SSet.{u}} {p : E ⟶ B} (s : B ⟶ E)
    (hs : s ≫ p = 𝟙 B) (v : B _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ pullback p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ B) :=
  pullback.lift ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ B) ≫ s) (𝟙 _)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

/-- The vertex selected by the section in the actual strict vertex fiber. -/
def fiberSectionVertex {E B : SSet.{u}} {p : E ⟶ B} (s : B ⟶ E) (hs : s ≫ p = 𝟙 B)
    (v : B _⦋0⦌) : (pullback p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ B)) _⦋0⦌ :=
  SSet.yonedaEquiv (fiberSectionPoint s hs v)

private theorem const_fiberSectionVertex_fst {T E B : SSet.{u}} {p : E ⟶ B}
    (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) (v : B _⦋0⦌) :
    (SSet.const (fiberSectionVertex s hs v) : T ⟶ _) ≫
      pullback.fst p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ B) = SSet.const v ≫ s := by
  let a := fiberSectionPoint s hs v
  have ha : (SSet.const (fiberSectionVertex s hs v) : (Δ[0] : SSet.{u}) ⟶ _) = a :=
    (SSet.yonedaEquiv_symm_zero (fiberSectionVertex s hs v)).symm.trans
      (Equiv.symm_apply_apply _ a)
  let i := SSet.stdSimplex.isTerminalObj₀.from T
  rw [← show i ≫ (SSet.const (fiberSectionVertex s hs v) : (Δ[0] : SSet.{u}) ⟶ _) =
    (SSet.const (fiberSectionVertex s hs v) : T ⟶ _) from SSet.comp_const _ _,
    ha, Category.assoc, show a ≫ pullback.fst p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ B) =
      (SSet.const v : (Δ[0] : SSet.{u}) ⟶ B) ≫ s from pullback.lift_fst _ _ _,
    ← Category.assoc, SSet.comp_const]

private def verticalCylinderEquivAtVertex {T E B : SSet.{u}} {p : E ⟶ B}
    (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) (v : B _⦋0⦌) :
    {f : (Δ[1] : SSet.{u}) ⊗ T ⟶ E //
      f ≫ p = snd (Δ[1] : SSet.{u}) T ≫ SSet.const v ∧
      leftCylinderEndpoint 0 T ≫ f = SSet.const v ≫ s ∧
      leftCylinderEndpoint 1 T ≫ f = SSet.const v ≫ s} ≃
    {f : (Δ[1] : SSet.{u}) ⊗ T ⟶ pullback p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ B) //
      leftCylinderEndpoint 0 T ≫ f = SSet.const (fiberSectionVertex s hs v) ∧
      leftCylinderEndpoint 1 T ≫ f = SSet.const (fiberSectionVertex s hs v)} := by
  let j : (Δ[0] : SSet.{u}) ⟶ B := SSet.const v
  let i := SSet.stdSimplex.isTerminalObj₀.from ((Δ[1] : SSet.{u}) ⊗ T)
  let P := pullback.fst p j
  let liftPath (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ E)
      (hf : f ≫ p = snd (Δ[1] : SSet.{u}) T ≫ SSet.const v) : _ ⟶ pullback p j :=
    pullback.lift f i (by
      change f ≫ p = i ≫ (SSet.const v : (Δ[0] : SSet.{u}) ⟶ B)
      rw [hf, SSet.comp_const, SSet.comp_const])
  have liftEndpoint (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ E)
      (hf : f ≫ p = snd (Δ[1] : SSet.{u}) T ≫ SSet.const v)
      (k : Fin 2) (hk : leftCylinderEndpoint k T ≫ f = SSet.const v ≫ s) :
      leftCylinderEndpoint k T ≫ liftPath f hf = SSet.const (fiberSectionVertex s hs v) := by
    apply pullback.hom_ext
    · change (leftCylinderEndpoint k T ≫ liftPath f hf) ≫ P =
        (SSet.const (fiberSectionVertex s hs v) : T ⟶ pullback p j) ≫ P
      rw [Category.assoc, show liftPath f hf ≫ P = f from pullback.lift_fst _ _ _,
        const_fiberSectionVertex_fst, hk]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have projectEndpoint (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ pullback p j) (k : Fin 2)
      (hf : leftCylinderEndpoint k T ≫ f = SSet.const (fiberSectionVertex s hs v)) :
      leftCylinderEndpoint k T ≫ (f ≫ P) = SSet.const v ≫ s := by
    rw [← Category.assoc, hf, const_fiberSectionVertex_fst]
  have projectBase (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ pullback p j) :
      (f ≫ P) ≫ p = snd (Δ[1] : SSet.{u}) T ≫ SSet.const v := by
    change (f ≫ pullback.fst p j) ≫ p = _
    calc
      _ = (f ≫ pullback.snd p j) ≫ j := by
        rw [Category.assoc, pullback.condition, ← Category.assoc]
      _ = SSet.const v := SSet.comp_const _ _
      _ = _ := (SSet.comp_const _ _).symm
  refine
    { toFun := fun f ↦ ⟨liftPath f.val f.property.1,
        liftEndpoint f.val f.property.1 0 f.property.2.1,
        liftEndpoint f.val f.property.1 1 f.property.2.2⟩
      invFun := fun f ↦ ⟨f.val ≫ P, projectBase _, projectEndpoint _ 0 f.property.1,
        projectEndpoint _ 1 f.property.2⟩
      left_inv := fun f ↦ Subtype.ext (pullback.lift_fst _ _ _)
      right_inv := fun f ↦ Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)) }

private def fiberwiseBasedLoopsVertexTestEquiv {T E B : SSet.{u}} {p : E ⟶ B}
    (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) (v : B _⦋0⦌) :
    (T ⟶ pullback (fiberwiseBasedLoopsProjection s hs) (SSet.const v : (Δ[0] : SSet.{u}) ⟶ B)) ≃
      (T ⟶ cylinderMappingFiber (fiberSectionVertex s hs v) (fiberSectionVertex s hs v)) :=
  (homFiberAtVertexEquiv (fiberwiseBasedLoopsProjection s hs) v).trans
    ((fiberwiseBasedLoopsHomEquiv s hs (SSet.const v)).trans
      ((verticalCylinderEquivAtVertex s hs v).trans
        (cylinderMappingFiberHomEquiv (fiberSectionVertex s hs v) (fiberSectionVertex s hs v)).symm))

private theorem fiberwiseBasedLoopsVertexTestEquiv_path {T E B : SSet.{u}} {p : E ⟶ B}
    (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) (v : B _⦋0⦌)
    (a : T ⟶ pullback (fiberwiseBasedLoopsProjection s hs) (SSet.const v : Δ[0] ⟶ B)) :
    let b := fiberSectionVertex s hs v
    (cylinderMappingFiberHomEquiv b b (fiberwiseBasedLoopsVertexTestEquiv s hs v a)).val ≫
      pullback.fst p (SSet.const v : Δ[0] ⟶ B) =
      uncurry ((a ≫ pullback.fst (fiberwiseBasedLoopsProjection s hs) (SSet.const v : Δ[0] ⟶ B)) ≫
        fiberwiseBasedLoopsPath s hs) := by
  simp only [fiberwiseBasedLoopsVertexTestEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact pullback.lift_fst _ _ _

private theorem fiberwiseBasedLoopsVertexTestEquiv_naturality {S T E B : SSet.{u}} {p : E ⟶ B}
    (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) (v : B _⦋0⦌) (k : S ⟶ T)
    (a : T ⟶ pullback (fiberwiseBasedLoopsProjection s hs) (SSet.const v : Δ[0] ⟶ B)) :
    fiberwiseBasedLoopsVertexTestEquiv s hs v (k ≫ a) =
      k ≫ fiberwiseBasedLoopsVertexTestEquiv s hs v a := by
  apply (cylinderMappingFiberHomEquiv (fiberSectionVertex s hs v)
    (fiberSectionVertex s hs v)).injective
  apply Subtype.ext
  rw [cylinderMappingFiberHomEquiv_naturality]
  apply pullback.hom_ext
  · rw [Category.assoc]
    rw [fiberwiseBasedLoopsVertexTestEquiv_path, fiberwiseBasedLoopsVertexTestEquiv_path,
      ← uncurry_natural_left]
    simp only [Category.assoc]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The actual vertex fiber is canonically the strict cylinder loop space of the original
vertex fiber, based at the section's value. -/
def fiberwiseBasedLoopsVertexFiberIso {E B : SSet.{u}} {p : E ⟶ B}
    (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) (v : B _⦋0⦌) :
    pullback (fiberwiseBasedLoopsProjection s hs) (SSet.const v : Δ[0] ⟶ B) ≅
      cylinderMappingFiber (fiberSectionVertex s hs v) (fiberSectionVertex s hs v) where
  hom := fiberwiseBasedLoopsVertexTestEquiv s hs v (𝟙 _)
  inv := (fiberwiseBasedLoopsVertexTestEquiv s hs v).symm (𝟙 _)
  hom_inv_id := by
    apply (fiberwiseBasedLoopsVertexTestEquiv s hs v).injective
    rw [fiberwiseBasedLoopsVertexTestEquiv_naturality, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← fiberwiseBasedLoopsVertexTestEquiv_naturality, Category.comp_id, Equiv.apply_symm_apply]

/-- The vertex-fiber isomorphism retains the entire vertical path after projection to the
original total space. -/
theorem fiberwiseBasedLoopsVertexFiberIso_path {T E B : SSet.{u}} {p : E ⟶ B}
    (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) (v : B _⦋0⦌)
    (a : T ⟶ pullback (fiberwiseBasedLoopsProjection s hs) (SSet.const v : Δ[0] ⟶ B)) :
    let b := fiberSectionVertex s hs v
    (cylinderMappingFiberHomEquiv b b (a ≫ (fiberwiseBasedLoopsVertexFiberIso s hs v).hom)).val ≫
      pullback.fst p (SSet.const v : Δ[0] ⟶ B) =
      uncurry ((a ≫ pullback.fst (fiberwiseBasedLoopsProjection s hs) (SSet.const v : Δ[0] ⟶ B)) ≫
        fiberwiseBasedLoopsPath s hs) := by
  dsimp only [fiberwiseBasedLoopsVertexFiberIso]
  rw [← fiberwiseBasedLoopsVertexTestEquiv_naturality, Category.comp_id]
  exact fiberwiseBasedLoopsVertexTestEquiv_path s hs v a

end

end LeanFormalizations.Quasicategories
