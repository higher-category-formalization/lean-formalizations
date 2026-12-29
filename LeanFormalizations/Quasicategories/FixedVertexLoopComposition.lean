module

public import LeanFormalizations.Quasicategories.FixedVertexSpineComposition
import all LeanFormalizations.Quasicategories.FixedVertexSpineComposition
import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms
public import LeanFormalizations.Quasicategories.SimplicialLoopMaps
import LeanFormalizations.InfinityCosmos.LeibnizCotensor

/-!
# Simultaneously unital fixed-vertex spine composition

For a quasicategory with a specified vertex, choose a section of the actual
binary spine restriction that agrees with both standard degeneracies. Its
literal long-edge composite has the distinguished identity loop as a strict
unit on both ordered axes. This is the pointed composition used in Cisinski 3.8.2.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.SimplicialLoopSpaces

noncomputable section

/-- Vary the first input and hold the second at the specified point. -/
@[expose]
def leftAxis {A : SSet.{u}} (b : A _⦋0⦌) : A ⟶ A ⊗ A :=
  lift (𝟙 A) (SSet.const b)

/-- Hold the first input at the specified point and vary the second. -/
@[expose]
def rightAxis {A : SSet.{u}} (b : A _⦋0⦌) : A ⟶ A ⊗ A :=
  lift (SSet.const b) (𝟙 A)

open scoped SSet.modelCategoryQuillen in
private theorem exists_section_with_axes {A T : SSet.{u}} (b : A _⦋0⦌) (q : T ⟶ A ⊗ A)
    (hq : (monomorphisms SSet.{u}).rlp q)
    (l r : A ⟶ T) (hl : l ≫ q = leftAxis b) (hr : r ≫ q = rightAxis b)
    (hpoint : l.app _ b = r.app _ b) :
    ∃ s : A ⊗ A ⟶ T, s ≫ q = 𝟙 _ ∧ leftAxis b ≫ s = l ∧ rightAxis b ≫ s = r := by
  let P : SSet.{u} := Δ[0]
  let p : P ⟶ A := SSet.const b
  let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) p p
  have hp : Mono p := SSet.stdSimplex.isTerminalObj₀.mono_from p
  let left := fst A P ≫ l
  let right := snd P A ≫ r
  have hagree : (p ▷ P) ≫ left = (P ◁ p) ≫ right := by
    show (p ▷ P) ≫ fst A P ≫ l = (P ◁ p) ≫ snd P A ≫ r
    rw [whiskerRight_fst_assoc, whiskerLeft_snd_assoc]
    change fst P P ≫ SSet.const b ≫ l = snd P P ≫ SSet.const b ≫ r
    rw [SSet.const_comp, SSet.const_comp, SSet.comp_const, SSet.comp_const, hpoint]
  let gl := po.isPushout.desc left right hagree
  have hleft : fst A P ≫ leftAxis b = A ◁ p := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [leftAxis]
    · simp [leftAxis, p, SSet.comp_const]
  have hright : snd P A ≫ rightAxis b = p ▷ A := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [rightAxis, p, SSet.comp_const]
    · simp [rightAxis]
  have hinl : po.inl ≫ po.ι = A ◁ p := po.inl_ι
  have hinr : po.inr ≫ po.ι = p ▷ A := po.inr_ι
  have hgl : gl ≫ q = po.ι := by
    apply po.hom_ext
    · rw [← Category.assoc, show po.inl ≫ gl = left from po.isPushout.inl_desc _ _ _,
        hinl]
      change (fst A P ≫ l) ≫ q = A ◁ p
      rw [Category.assoc, hl, hleft]
    · rw [← Category.assoc, show po.inr ≫ gl = right from po.isPushout.inr_desc _ _ _,
        hinr]
      change (snd P A ≫ r) ≫ q = p ▷ A
      rw [Category.assoc, hr, hright]
  have hs : CommSq gl po.ι q (𝟙 (A ⊗ A)) :=
    ⟨hgl.trans (Category.comp_id po.ι).symm⟩
  have hmono : Mono po.ι := mono_pushoutProduct po
  obtain ⟨s⟩ := (hq po.ι hmono).sq_hasLift hs |>.exists_lift
  have : Epi (fst A P) := epi_of_epi_fac (lift_fst (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from A))
  have : Epi (snd P A) := epi_of_epi_fac (lift_snd (SSet.stdSimplex.isTerminalObj₀.from A) (𝟙 A))
  refine ⟨s.l, s.fac_right, ?_, ?_⟩
  · apply (cancel_epi (fst A P)).mp
    rw [← Category.assoc, hleft, ← hinl, Category.assoc, s.fac_left]
    exact po.isPushout.inl_desc _ _ _
  · apply (cancel_epi (snd P A)).mp
    rw [← Category.assoc, hright, ← hinr, Category.assoc, s.fac_left]
    exact po.isPushout.inr_desc _ _ _

end

end LeanFormalizations.Quasicategories.SimplicialLoopSpaces

namespace LeanFormalizations.Quasicategories.SimplexCoordinate.FixedVertexCore

open SimplicialLoopSpaces

noncomputable section

/-- The binary spine with all three vertices at the specified point. -/
abbrev repeatedSpineVertices {X : SSet.{u}} (x : X _⦋0⦌) : Fin 3 → X _⦋0⦌ :=
  fun _ ↦ x

private abbrev triangleFiber {X : SSet.{u}} (x : X _⦋0⦌) :=
  fixedCore (liftedSimplexVertices.{u} 1) (repeatedSpineVertices x ∘ ULift.down)

private abbrev triangleAmbient {X : SSet.{u}} (x : X _⦋0⦌) :
    triangleFiber x ⟶ (ihom (Δ[2] : SSet.{u})).obj X :=
  pullback.fst _ _ ≫ (equivalenceCore _).ι

private theorem loop_inclusion_evaluation {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) (i : Fin 2) :
    cylinderMappingFiberInclusion x x ≫
      PointwiseIsomorphisms.evaluation (Δ[1] : SSet.{u}) X (stdSimplex.obj₀Equiv.symm i) =
        SSet.const x := by
  have h := (isPullback_cylinderEndpoints x x).w
  fin_cases i
  · have hi := congrArg (fun k ↦ k ≫ fst X X) h
    simp only [Category.assoc, arrowEndpoints, lift_fst] at hi
    have hc : (SSet.const (Y := X ⊗ X) (x, x) : Δ[0] ⟶ X ⊗ X) ≫ fst X X =
        SSet.const x := rfl
    rw [hc, SSet.comp_const] at hi
    exact hi
  · have hi := congrArg (fun k ↦ k ≫ snd X X) h
    simp only [Category.assoc, arrowEndpoints, lift_snd] at hi
    have hc : (SSet.const (Y := X ⊗ X) (x, x) : Δ[0] ⟶ X ⊗ X) ≫ snd X X =
        SSet.const x := rfl
    rw [hc, SSet.comp_const] at hi
    exact hi

private theorem sigma_vertex_cases (i : Fin 2) (j : Fin 3) :
    (stdSimplex.σ i : (Δ[2] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
        (liftedSimplexVertices.{u} 1 (ULift.up j)) = stdSimplex.obj₀Equiv.symm 0 ∨
      (stdSimplex.σ i : (Δ[2] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
        (liftedSimplexVertices.{u} 1 (ULift.up j)) = stdSimplex.obj₀Equiv.symm 1 := by
  rw [liftedSimplexVertices_apply]
  fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl

private abbrev degenerateAmbient {X : SSet.{u}} (x : X _⦋0⦌) (i : Fin 2) :
    loopSpace x ⟶ (ihom (Δ[2] : SSet.{u})).obj X :=
  cylinderMappingFiberInclusion x x ≫ (pre (stdSimplex.σ i)).app X

private theorem degenerateAmbient_fixed {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) (i : Fin 2) :
    degenerateAmbient x i ≫ orderedEval (liftedSimplexVertices.{u} 1) X =
      cylinderEndpointProjection x x ≫ orderedPoint (repeatedSpineVertices x ∘ ULift.down) := by
  apply Pi.hom_ext
  rintro ⟨j⟩
  simp only [Category.assoc, orderedEval_π, orderedPoint_π, SSet.comp_const]
  rw [PointwiseIsomorphisms.evaluation_precomposition]
  rcases sigma_vertex_cases i j with h | h
  · rw [h, loop_inclusion_evaluation x 0]
    rfl
  · rw [h, loop_inclusion_evaluation x 1]
    rfl

private def degenerateTriangle {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌)
    (i : Fin 2) : loopSpace x ⟶ triangleFiber x :=
  (isPullback_fixedCore_ambient (liftedSimplexVertices.{u} 1) (repeatedSpineVertices x ∘ ULift.down)).lift
    (degenerateAmbient x i) (cylinderEndpointProjection x x) (degenerateAmbient_fixed x i)

private theorem degenerateTriangle_ambient {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌)
    (i : Fin 2) : degenerateTriangle x i ≫ triangleAmbient x = degenerateAmbient x i :=
  (isPullback_fixedCore_ambient _ _).lift_fst _ _ _

private theorem sigma_long (i : Fin 2) :
    simplexLongEdge.{u} 0 ≫ (stdSimplex.σ i : (Δ[2] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ := by
  change SSet.stdSimplex.map (SimplexCategory.diag 2) ≫
    SSet.stdSimplex.map (SimplexCategory.σ i) = 𝟙 (Δ[1] : SSet.{u})
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
  congr 1
  ext k
  fin_cases i <;> fin_cases k <;> rfl

private theorem degenerateTriangle_long {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) (i : Fin 2) :
    degenerateTriangle x i ≫ fixedVertexLongEdge 0 (repeatedSpineVertices x) = 𝟙 _ := by
  apply (isPullback_cylinderEndpoints x x).hom_ext
  · change (degenerateTriangle x i ≫ fixedVertexLongEdge 0 (repeatedSpineVertices x)) ≫
      cylinderMappingFiberInclusion x x = 𝟙 _ ≫ cylinderMappingFiberInclusion x x
    rw [Category.assoc, fixedVertexLongEdge_inclusion, Category.id_comp]
    change (degenerateTriangle x i) ≫ triangleAmbient x ≫ (pre (simplexLongEdge 0)).app X = _
    rw [← Category.assoc, degenerateTriangle_ambient, Category.assoc, ← NatTrans.comp_app,
      ← pre_map, sigma_long, pre_id, NatTrans.id_app, Category.comp_id]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private abbrev shortEdge (j : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  SSet.yonedaEquiv.symm ((spinePath 2).arrow j) ≫ (spineSubcomplex 2).ι

private theorem shortEdge_zero : shortEdge.{u} 0 = stdSimplex.δ (2 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change ((spinePath 2).arrow 0).val = _
  rw [spinePath_arrow_coe]
  ext k
  fin_cases k <;> rfl

private theorem shortEdge_one : shortEdge.{u} 1 = stdSimplex.δ (0 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change ((spinePath 2).arrow 1).val = _
  rw [spinePath_arrow_coe]
  ext k
  fin_cases k <;> rfl

private theorem degenerateTriangle_short {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) (i j : Fin 2) :
    (cylinderMappingFiberHomEquiv x x
      (degenerateTriangle x i ≫ fixedVertexSpineRestriction 0 (repeatedSpineVertices x) ≫
        Pi.π (spineFactors (repeatedSpineVertices x)) j)).val =
      shortEdge j ▷ loopSpace x ≫ stdSimplex.σ i ▷ loopSpace x ≫
        (cylinderMappingFiberHomEquiv x x (𝟙 (loopSpace x))).val := by
  refine (fixedVertexSpineRestriction_component 0 (repeatedSpineVertices x) (degenerateTriangle x i) j).trans ?_
  change (SSet.yonedaEquiv.symm ((spinePath 2).arrow j)) ▷ loopSpace x ≫
    uncurry (degenerateTriangle x i ≫ triangleAmbient x ≫
      (pre (spineSubcomplex 2).ι).app X) = _
  rw [← Category.assoc (degenerateTriangle x i), degenerateTriangle_ambient, uncurry_pre_app,
    ← comp_whiskerRight_assoc, uncurry_pre_app, cylinderMappingFiberHomEquiv_uncurry]
  change shortEdge j ▷ loopSpace x ≫ stdSimplex.σ i ▷ loopSpace x ≫
      uncurry (cylinderMappingFiberInclusion x x) =
    shortEdge j ▷ loopSpace x ≫ stdSimplex.σ i ▷ loopSpace x ≫
      uncurry (𝟙 (loopSpace x) ≫ cylinderMappingFiberInclusion x x)
  rw [Category.id_comp]

private theorem tensor_constant_source {T : SSet.{u}} (i : Fin 2) :
    (SSet.const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ▷ T =
      snd _ _ ≫ leftCylinderEndpoint i T := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]

private theorem degenerateTriangle_axis_component {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) (i j : Fin 2) :
    degenerateTriangle x i ≫ fixedVertexSpineRestriction 0 (repeatedSpineVertices x) ≫
        Pi.π (spineFactors (repeatedSpineVertices x)) j =
      if i = j then SSet.const (loopBasepoint x) else 𝟙 (loopSpace x) := by
  let Y := loopSpace x
  let run := (cylinderMappingFiberHomEquiv x x (𝟙 Y)).val
  apply (cylinderMappingFiberHomEquiv x x).injective
  apply Subtype.ext
  rw [degenerateTriangle_short]
  change shortEdge j ▷ Y ≫ stdSimplex.σ i ▷ Y ≫ run = _
  obtain rfl | rfl : i = 0 ∨ i = 1 := by revert i; decide
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by revert j; decide
    · rw [shortEdge_zero, ite_eq_left rfl, loopBasepoint_constant_run]
      have h := stdSimplex.{u}.δ_comp_σ_of_gt (n := 0) (i := 1) (j := 0) (by decide)
      rw [show (1 : Fin 2).succ = 2 by decide, show (0 : Fin 1).castSucc = 0 by decide,
        stdSimplex.δ_one_eq_const, SSet.comp_const] at h
      rw [← Category.assoc, ← comp_whiskerRight, h, tensor_constant_source, Category.assoc,
        (cylinderMappingFiberHomEquiv x x (𝟙 Y)).property.1, SSet.comp_const]
    · rw [shortEdge_one, ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
      rw [← Category.assoc, ← comp_whiskerRight,
        dsimp% stdSimplex.δ_comp_σ_self (i := (0 : Fin 2)), id_whiskerRight, Category.id_comp]
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by revert j; decide
    · rw [shortEdge_zero, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      rw [← Category.assoc, ← comp_whiskerRight,
        dsimp% stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2)), id_whiskerRight, Category.id_comp]
    · rw [shortEdge_one, ite_eq_left rfl, loopBasepoint_constant_run]
      have h := stdSimplex.{u}.δ_comp_σ_of_le (n := 0) (i := 0) (j := 0) (by decide)
      rw [show (0 : Fin 2).castSucc = 0 by decide, show (0 : Fin 1).succ = 1 by decide,
        stdSimplex.δ_zero_eq_const, SSet.comp_const] at h
      rw [← Category.assoc, ← comp_whiskerRight, h, tensor_constant_source, Category.assoc,
        (cylinderMappingFiberHomEquiv x x (𝟙 Y)).property.2, SSet.comp_const]

private theorem degenerateTriangle_agree {X T : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    SSet.const (X := T) (loopBasepoint x) ≫ degenerateTriangle x 0 =
      SSet.const (X := T) (loopBasepoint x) ≫ degenerateTriangle x 1 := by
  let g : T ⟶ loopSpace x := SSet.const (loopBasepoint x)
  have hh (i : Fin 2) : uncurry ((g ≫ degenerateTriangle x i) ≫ triangleAmbient x) =
      SSet.const x := by
    rw [Category.assoc, degenerateTriangle_ambient]
    change uncurry (g ≫ cylinderMappingFiberInclusion x x ≫ (pre (stdSimplex.σ i)).app X) = _
    have hgin : uncurry (g ≫ cylinderMappingFiberInclusion x x) =
        (cylinderMappingFiberHomEquiv x x g).val := (cylinderMappingFiberHomEquiv_uncurry x x g).symm
    rw [← Category.assoc, uncurry_pre_app, hgin,
      show g = SSet.const (loopBasepoint x) from rfl, loopBasepoint_constant_run, SSet.comp_const]
  apply (isPullback_fixedCore_ambient (liftedSimplexVertices.{u} 1) (repeatedSpineVertices x ∘ ULift.down)).hom_ext
  · change (g ≫ degenerateTriangle x 0) ≫ triangleAmbient x =
      (g ≫ degenerateTriangle x 1) ≫ triangleAmbient x
    apply uncurry_injective
    exact (hh 0).trans (hh 1).symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The two actual consecutive mapping fibers for three copies of the basepoint. -/
abbrev spinePair {X : SSet.{u}} (x : X _⦋0⦌) :=
  ∏ᶜ spineFactors (repeatedSpineVertices x)

private def orderedProjection {X : SSet.{u}} (x : X _⦋0⦌) (i : Fin 2) :
    loopSpace x ⊗ loopSpace x ⟶ loopSpace x :=
  if i = 0 then fst _ _ else snd _ _

private def spinePairOut {X : SSet.{u}} (x : X _⦋0⦌) :
    spinePair x ⟶ loopSpace x ⊗ loopSpace x :=
  lift (Pi.π (spineFactors (repeatedSpineVertices x)) 0) (Pi.π (spineFactors (repeatedSpineVertices x)) 1)

private def spinePairIn {X : SSet.{u}} (x : X _⦋0⦌) :
    loopSpace x ⊗ loopSpace x ⟶ spinePair x :=
  Pi.lift (orderedProjection x)

/-- The product indexed by the two spine edges is the ordered binary product. -/
def spinePairIso {X : SSet.{u}} (x : X _⦋0⦌) :
    spinePair x ≅ loopSpace x ⊗ loopSpace x where
  hom := spinePairOut x
  inv := spinePairIn x
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by revert i; decide
    · rw [Category.assoc, spinePairIn, Pi.lift_comp_π, orderedProjection, ite_eq_left rfl,
        spinePairOut, lift_fst, Category.id_comp]
    · rw [Category.assoc, spinePairIn, Pi.lift_comp_π, orderedProjection,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0), spinePairOut, lift_snd, Category.id_comp]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [spinePairOut, Category.assoc, lift_fst, spinePairIn, Pi.lift_comp_π,
        Category.id_comp, orderedProjection, ite_true]
    · simp only [spinePairOut, Category.assoc, lift_snd, spinePairIn, Pi.lift_comp_π,
        Category.id_comp, orderedProjection, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

theorem spinePairIso_inv_π {X : SSet.{u}} (x : X _⦋0⦌) (i : Fin 2) :
    (spinePairIso x).inv ≫ Pi.π (spineFactors (repeatedSpineVertices x)) i =
      if i = 0 then fst _ _ else snd _ _ :=
  Pi.lift_comp_π _ _

private def binarySpineRestriction {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    triangleFiber x ⟶ loopSpace x ⊗ loopSpace x :=
  fixedVertexSpineRestriction 0 (repeatedSpineVertices x) ≫ (spinePairIso x).hom

private theorem degenerateTriangle_axis_left {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) :
    degenerateTriangle x 1 ≫ binarySpineRestriction x = leftAxis (loopBasepoint x) := by
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [binarySpineRestriction, spinePairIso, spinePairOut, leftAxis, Category.assoc,
      lift_fst, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using
        degenerateTriangle_axis_component x 1 0
  · simpa only [binarySpineRestriction, spinePairIso, spinePairOut, leftAxis, Category.assoc,
      lift_snd, ite_true] using degenerateTriangle_axis_component x 1 1

private theorem degenerateTriangle_axis_right {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) :
    degenerateTriangle x 0 ≫ binarySpineRestriction x = rightAxis (loopBasepoint x) := by
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [binarySpineRestriction, spinePairIso, spinePairOut, rightAxis, Category.assoc,
      lift_fst, ite_true] using degenerateTriangle_axis_component x 0 0
  · simpa only [binarySpineRestriction, spinePairIso, spinePairOut, rightAxis, Category.assoc,
      lift_snd, ite_eq_right (by decide : (0 : Fin 2) ≠ 1)] using
        degenerateTriangle_axis_component x 0 1

/-- Compose the selected triangle with the literal long-edge restriction. -/
@[expose]
def binaryLoopComposition {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌)
    (s : SpineSection 0 (repeatedSpineVertices x)) : loopSpace x ⊗ loopSpace x ⟶ loopSpace x :=
  (spinePairIso x).inv ≫ compositionOfSection 0 (repeatedSpineVertices x) s

open scoped SSet.modelCategoryQuillen in
open HomotopicalAlgebra in
attribute [local instance] KanQuillen.model in
theorem exists_unital_binaryLoopComposition {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) :
    ∃ s : SpineSection 0 (repeatedSpineVertices x),
      leftAxis (loopBasepoint x) ≫ binaryLoopComposition x s = 𝟙 _ ∧
      rightAxis (loopBasepoint x) ≫ binaryLoopComposition x s = 𝟙 _ := by
  have hsp := (trivialFibrations_spineComparison 0 (repeatedSpineVertices x)).2.2
  rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq] at hsp
  have hrlp : (monomorphisms SSet.{u}).rlp (binarySpineRestriction x) :=
    (monomorphisms SSet.{u}).rlp.comp_mem _ _ hsp (rlp_of_isIso _ _)
  have hagree : (degenerateTriangle x 1).app _ (loopBasepoint x) =
      (degenerateTriangle x 0).app _ (loopBasepoint x) := by
    have h := congrArg SSet.yonedaEquiv (degenerateTriangle_agree (T := Δ[0]) x).symm
    simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h
  obtain ⟨t, ht, hl, hr⟩ := exists_section_with_axes (loopBasepoint x) _ hrlp
    (degenerateTriangle x 1) (degenerateTriangle x 0)
    (degenerateTriangle_axis_left x) (degenerateTriangle_axis_right x) hagree
  let s : SpineSection 0 (repeatedSpineVertices x) := ⟨(spinePairIso x).hom ≫ t, by
    apply (cancel_mono (spinePairIso x).hom).mp
    change (((spinePairIso x).hom ≫ t) ≫ fixedVertexSpineRestriction 0 (repeatedSpineVertices x)) ≫
      (spinePairIso x).hom = 𝟙 _ ≫ (spinePairIso x).hom
    simp only [Category.assoc, Category.id_comp]
    change (spinePairIso x).hom ≫ (t ≫ binarySpineRestriction x) = (spinePairIso x).hom
    rw [ht, Category.comp_id]⟩
  have hm : binaryLoopComposition x s = t ≫ fixedVertexLongEdge 0 (repeatedSpineVertices x) := by
    change (spinePairIso x).inv ≫ ((spinePairIso x).hom ≫ t) ≫
      fixedVertexLongEdge 0 (repeatedSpineVertices x) = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  refine ⟨s, ?_, ?_⟩
  · rw [hm, ← Category.assoc, hl, degenerateTriangle_long]
  · rw [hm, ← Category.assoc, hr, degenerateTriangle_long]

end

end LeanFormalizations.Quasicategories.SimplexCoordinate.FixedVertexCore
