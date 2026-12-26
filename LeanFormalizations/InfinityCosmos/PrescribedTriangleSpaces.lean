module

public import LeanFormalizations.InfinityCosmos.PrescribedExtensionComparison
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanPullbackCospans
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# The Kan space of triangles with three fixed edges

Glue the boundary before asking whether it has a filler. The face-cover
argument adapts [Mathlib's horn colimit][horn] by Joël Riou and Nick Ward
(copyright 2025 Joël Riou, Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`).
Here the index set includes every face. We use the [boundary API][bdry] by
Johan Commelin, Kim Morrison and Adam Topaz (copyright 2021 Kim Morrison).

[bdry]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.lean#L155-L205

[horn]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean#L140-L246
-/

public section

open CategoryTheory Limits MonoidalClosed HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe v

namespace LeanFormalizations.Quasicategories.PrescribedTriangle

noncomputable section

variable {Q R : SSet.{v}} {x y z : Q _⦋0⦌}
  (e : Q.Edge x y) (d : Q.Edge y z) (c : Q.Edge x z)

private theorem cover :
    Subcomplex.MulticoequalizerDiagram (boundary.{v} 2)
      (fun i : Fin 3 ↦ stdSimplex.face {i}ᶜ)
      (fun i j ↦ stdSimplex.face {i, j}ᶜ) where
  iSup_eq := (boundary_eq_iSup _).symm
  eq_inf i j := by rw [stdSimplex.face_inter_face]; congr; aesop

private def side (i : Fin 3) : (Δ[1] : SSet) ⟶ Q :=
  yonedaEquiv.symm (![d.edge, c.edge, e.edge] i)

private theorem overlap (i j : Fin 3) (h : i < j) :
    stdSimplex.δ (j.pred (Fin.ne_zero_of_lt h)) ≫ side e d c i =
    stdSimplex.δ (i.castPred (Fin.ne_last_of_lt h)) ≫ side e d c j := by
  apply yonedaEquiv.injective
  simp only [stdSimplex.yonedaEquiv_δ_comp, side, Equiv.apply_symm_apply]
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact d.tgt_eq.trans c.tgt_eq.symm
  · exact d.src_eq.trans e.tgt_eq.symm
  · exact c.src_eq.trans e.src_eq.symm

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
private def sides :
    Multicofork (cover.{v}.multispanIndex.toLinearOrder.map Subcomplex.toSSetFunctor) :=
  Multicofork.ofπ _ Q (fun i ↦ (stdSimplex.faceSingletonComplIso i).inv ≫ side e d c i) (by
    rintro ⟨⟨i, j⟩, h : i < j⟩
    dsimp
    rw [stdSimplex.homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_pred_assoc _ _ h,
      stdSimplex.homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_castPred_assoc _ _ h,
      overlap e d c i j h])

/-- The boundary whose faces in order 2, 0, 1 are e, d, c. -/
def rim : (∂Δ[2] : SSet) ⟶ Q := cover.isColimit'.desc (sides e d c)

set_option backward.isDefEq.respectTransparency.types false in
private theorem face (i : Fin 3) : boundary.ι i ≫ rim e d c = side e d c i := by
  rw [← cancel_epi (stdSimplex.faceSingletonComplIso i).inv]
  simpa [rim, sides] using! cover.isColimit'.fac (sides e d c) (.right i)

/-- Face 2 of the boundary is the first edge. -/
theorem rim₂ : boundary.ι 2 ≫ rim e d c = yonedaEquiv.symm e.edge := face e d c 2

/-- Face 0 of the boundary is the second edge. -/
theorem rim₀ : boundary.ι 0 ≫ rim e d c = yonedaEquiv.symm d.edge := face e d c 0

/-- Face 1 of the boundary is the long edge. -/
theorem rim₁ : boundary.ι 1 ≫ rim e d c = yonedaEquiv.symm c.edge := face e d c 1

theorem restrict_iff (t : (Δ[2] : SSet) ⟶ Q) :
    (boundary 2).ι ≫ t = rim e d c ↔
      Q.δ 2 (yonedaEquiv t) = e.edge ∧ Q.δ 0 (yonedaEquiv t) = d.edge ∧
      Q.δ 1 (yonedaEquiv t) = c.edge := by
  have aux (i : Fin 3) :
      boundary.ι i ≫ (boundary 2).ι ≫ t = boundary.ι i ≫ rim e d c ↔
      Q.δ i (yonedaEquiv t) = (![d.edge, c.edge, e.edge] i) := by
    rw [← Category.assoc, boundary.ι_ι, face, ← yonedaEquiv.injective.eq_iff,
      stdSimplex.yonedaEquiv_δ_comp, side, Equiv.apply_symm_apply]
  constructor
  · intro h
    exact ⟨(aux 2).mp (by rw [h]), (aux 0).mp (by rw [h]), (aux 1).mp (by rw [h])⟩
  · rintro ⟨he, hd, hc⟩
    apply boundary.hom_ext
    intro i
    apply (aux i).mpr
    fin_cases i
    · exact hd
    · exact hc
    · exact he

local instance : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint

variable {A B : SSet.{v}}

/-- A diagram as a point of the core of the diagram category. -/
def point (A Q : SSet.{v}) : (A ⟶ Q) ≃ (Δ[0] ⟶ extensionCore A Q) :=
  (functionSpaceVertexEquiv A Q).trans
    (yonedaEquiv.symm.trans (equivalenceCoreLiftEquiv _ _).symm)

theorem point_ι (t : A ⟶ Q) :
    point A Q t ≫ (equivalenceCore ((ihom A).obj Q)).ι =
      yonedaEquiv.symm (functionSpaceVertexEquiv _ _ t) :=
  (equivalenceCoreLiftEquiv _ _).apply_symm_apply _

/-- Restriction of a diagram agrees with restriction of its core point. -/
theorem point_pre (i : A ⟶ B) (t : B ⟶ Q) :
    point B Q t ≫ extensionCoreRestriction i Q = point A Q (i ≫ t) := by
  apply (equivalenceCoreLiftEquiv _ _).injective
  change (_ ≫ equivalenceCoreMap _) ≫ _ = _
  rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc]
  change (equivalenceCoreLiftEquiv _ _) (point B Q t) ≫ _ = _
  simp only [point, Equiv.trans_apply, Equiv.apply_symm_apply]
  apply yonedaEquiv.injective
  simp only [yonedaEquiv_comp, Equiv.apply_symm_apply, functionSpaceVertexEquiv_pre]

/-- Postcompose a diagram before or after passing to its core point. -/
theorem point_post (b : A ⟶ Q) (m : Q ⟶ R) :
    point A Q b ≫ extensionCorePostcomp A m = point A R (b ≫ m) := by
  apply (equivalenceCoreLiftEquiv _ _).injective
  change (_ ≫ equivalenceCoreMap _) ≫ _ = _
  rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc]
  change (equivalenceCoreLiftEquiv _ _) (point A Q b) ≫ _ = _
  simp only [point, Equiv.trans_apply, Equiv.apply_symm_apply]
  apply yonedaEquiv.injective
  simp only [yonedaEquiv_comp, Equiv.apply_symm_apply, functionSpaceVertexEquiv_post]

/-- Strict fiber on cores of the restriction to the specified three sides. -/
@[expose]
def space : SSet.{v} := prescribedExtensions (boundary 2).ι (point _ _ (rim e d c))

theorem kanComplex_space [Q.Quasicategory] : (space e d c).KanComplex := by
  let : Fibration (extensionCoreRestriction (boundary 2).ι Q) :=
    fibration_extensionCoreRestriction _ _
  let := kanFibration_pullback_snd (extensionCoreRestriction (boundary 2).ι Q)
    (point _ _ (rim e d c))
  unfold space prescribedExtensions
  exact isFibrant_of_fibration
    (pullback.snd (extensionCoreRestriction (boundary 2).ι Q) (point _ _ (rim e d c)))

/-- The full triangle, as a point in the core of the diagram category. -/
@[expose]
def forget : space e d c ⟶ extensionCore Δ[2] Q :=
  pullback.fst (extensionCoreRestriction (boundary 2).ι Q) (point _ _ (rim e d c))

/-- The restriction square is a strict pullback even for an unfillable rim. -/
theorem isPullback_forget :
    IsPullback (forget e d c) (stdSimplex.isTerminalObj₀.from (space e d c))
      (extensionCoreRestriction (boundary 2).ι Q) (point _ _ (rim e d c)) := by
  unfold forget space prescribedExtensions
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
    (pullback.snd (extensionCoreRestriction (boundary 2).ι Q) (point _ _ (rim e d c)))]
  exact IsPullback.of_hasPullback _ _

private theorem extPoint {a b : Δ[0] ⟶ space e d c}
    (h : a ≫ forget e d c = b ≫ forget e d c) : a = b := by
  unfold space at a b
  exact pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

private def encode (s : Edge.CompStruct e d c) : Δ[0] ⟶ space e d c :=
  pullback.lift (point _ _ (yonedaEquiv.symm s.simplex)) (𝟙 _)
    (show _ ≫ extensionCoreRestriction (boundary 2).ι Q =
      _ ≫ point _ _ (rim e d c) from by
        rw [point_pre, Category.id_comp]
        apply congrArg (point _ _)
        rw [restrict_iff, Equiv.apply_symm_apply]
        exact ⟨s.d₂, s.d₀, s.d₁⟩)

private theorem encode_forget (s : Edge.CompStruct e d c) :
    encode e d c s ≫ forget e d c = point _ _ (yonedaEquiv.symm s.simplex) :=
  pullback.lift_fst _ _ _

private theorem encode_bijective : Function.Bijective (encode e d c) := by
  constructor
  · intro s t h
    apply Edge.CompStruct.ext
    apply yonedaEquiv.symm.injective
    apply (point _ _).injective
    rw [← encode_forget, ← encode_forget, h]
  · intro a
    obtain ⟨t, ht⟩ := (point _ _).surjective (a ≫ forget e d c)
    have h : (boundary 2).ι ≫ t = rim e d c := by
      apply (point _ _).injective
      erw [← point_pre, ht, Category.assoc, forget, pullback.condition, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (a ≫ pullback.snd _ _) (𝟙 _), Category.id_comp]
    obtain ⟨he, hd, hc⟩ := (restrict_iff e d c t).mp h
    refine ⟨Edge.CompStruct.mk (yonedaEquiv t) he hd hc, extPoint e d c ?_⟩
    rw [encode_forget]
    change point _ _ (yonedaEquiv.symm (yonedaEquiv t)) = _
    rw [Equiv.symm_apply_apply, ht]

/-- The vertices are precisely the 2-simplices with the three fixed sides. -/
def vertexEquiv : Edge.CompStruct e d c ≃ (space e d c) _⦋0⦌ :=
  (Equiv.ofBijective _ (encode_bijective e d c)).trans yonedaEquiv

theorem vertexEquiv_forget (s : Edge.CompStruct e d c) :
    ((forget e d c) ≫ (equivalenceCore ((ihom Δ[2]).obj Q)).ι).app _
        (vertexEquiv e d c s) =
      functionSpaceVertexEquiv _ _ (yonedaEquiv.symm s.simplex) := by
  change (forget e d c ≫ (equivalenceCore ((ihom Δ[2]).obj Q)).ι).app _
    (yonedaEquiv (encode e d c s)) = _
  rw [← yonedaEquiv_comp, ← Category.assoc, encode_forget]
  change yonedaEquiv ((equivalenceCoreLiftEquiv _ _) (point _ _ _)) = _
  simp only [point, Equiv.trans_apply, Equiv.apply_symm_apply]

section Comparison

variable (m : Q ⟶ R) {x' y' z' : R _⦋0⦌}
  (e' : R.Edge x' y') (d' : R.Edge y' z') (c' : R.Edge x' z')
  (he : m.app _ e.edge = e'.edge) (hd : m.app _ d.edge = d'.edge)
  (hc : m.app _ c.edge = c'.edge)

include he hd hc in
theorem rim_post : rim e d c ≫ m = rim e' d' c' := by
  apply boundary.hom_ext
  intro i
  rw [← Category.assoc]
  apply yonedaEquiv.injective
  rw [face, face, SSet.yonedaEquiv_comp, side, side, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  fin_cases i
  · exact hd
  · exact hc
  · exact he

/-- The extension map with the image prescription identified by an equality. -/
def changeTarget (i : A ⟶ B) (b : Δ[0] ⟶ extensionCore A Q)
    (b' : Δ[0] ⟶ extensionCore A R) (h : b ≫ extensionCorePostcomp A m = b') :
    prescribedExtensions i b ⟶ prescribedExtensions i b' := by
  subst b'
  exact prescribedExtensionMap i m b

/-- The full triangle is postcomposed with m. The three equations allow
the endpoint types in the target to have been reindexed by equalities. -/
def map (he : m.app _ e.edge = e'.edge) (hd : m.app _ d.edge = d'.edge)
    (hc : m.app _ c.edge = c'.edge) : space e d c ⟶ space e' d' c' :=
  changeTarget m (boundary 2).ι (point _ _ (rim e d c)) (point _ _ (rim e' d' c'))
    ((point_post _ _).trans (congrArg (point _ _) (rim_post e d c m e' d' c' he hd hc)))

theorem changeTarget_fst (i : A ⟶ B) (b : Δ[0] ⟶ extensionCore A Q)
    (b' : Δ[0] ⟶ extensionCore A R) (h : b ≫ extensionCorePostcomp A m = b') :
    changeTarget m i b b' h ≫ pullback.fst (extensionCoreRestriction i R) b' =
      pullback.fst (extensionCoreRestriction i Q) b ≫ extensionCorePostcomp B m := by
  subst b'
  exact prescribedExtensionMap_fst i m b

theorem changeTarget_inverse [Q.Quasicategory] [R.Quasicategory]
    (i : A ⟶ B) [Mono i] (b : Δ[0] ⟶ extensionCore A Q)
    (b' : Δ[0] ⟶ extensionCore A R) (h : b ≫ extensionCorePostcomp A m = b')
    (hm : categoricalEquivalences m) :
    HasSimplicialHomotopyInverse (changeTarget m i b b' h) := by
  subst b'
  exact hasSimplicialHomotopyInverse_prescribedExtensionMap i m b hm

theorem map_forget :
    map e d c m e' d' c' he hd hc ≫ forget e' d' c' =
      forget e d c ≫ extensionCorePostcomp Δ[2] m := by
  unfold map forget
  exact changeTarget_fst _ _ _ _ _

theorem hasSimplicialHomotopyInverse_map [Q.Quasicategory] [R.Quasicategory]
    (hm : categoricalEquivalences m) :
    HasSimplicialHomotopyInverse (map e d c m e' d' c' he hd hc) := by
  unfold map
  exact changeTarget_inverse _ _ _ _ _ hm

end Comparison

end

end LeanFormalizations.Quasicategories.PrescribedTriangle
