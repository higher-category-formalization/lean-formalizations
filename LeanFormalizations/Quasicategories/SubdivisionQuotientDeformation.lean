module

public import LeanFormalizations.Quasicategories.SubdivisionCollapseQuotient
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.KanSimplexCriterion
import LeanFormalizations.Quasicategories.SimplicialLeftAdjointMonomorphisms
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveAdjunction

/-!
# Deforming the quotient of subdivision onto the standard simplex

In the [simplex case of HTT Proposition 2.2.2.7](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L303-L326),
the maximum map on the quotient model has a section in each degree.
It sends a vertex to the initial segment ending there. Enlarging a subset
to the initial segment ending at its maximum induces a simplicial deformation.
The induced realization comparison is inverted by Kan replacement on
every simplicial set, by reduction to these components.

The sections need not be cosimplicially natural. The natural identification
of the model with the coherent Hom of the collapsed cone, and comparison
of the Kan localization with geometric weak equivalences, are separate.
-/

@[expose] public section

open CategoryTheory Opposite PartialOrder SSet MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

namespace SubdivisionCollapseQuotient

/-- The initial segment ending at a given vertex, ordered by inclusion. -/
def initialSegment (n : ℕ) :
    ULift.{u} (Fin (n + 1)) →o NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) where
  toFun i :=
    { finset := Finset.univ.filter (· ≤ i)
      nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
      comparable := fun _ _ ↦ le_total _ _ }
  monotone' _ _ h := Finset.monotone_filter_right _ (fun _ _ hx ↦ hx.trans h)

variable {n d : ℕ}

@[simp]
theorem maximum_initialSegment (i : ULift.{u} (Fin (n + 1))) :
    subdivisionMaximum n (initialSegment n i) = i := by
  apply (Finset.max'_eq_iff _ (initialSegment n i).nonempty i).mpr
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
    fun _ h ↦ (Finset.mem_filter.mp h).2⟩

theorem le_initialSegment_maximum (s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
    s ≤ initialSegment n (subdivisionMaximum n s) := by
  rw [NonemptyFiniteChains.le_iff]
  exact fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.finset.le_max' x hx⟩

/-- The initial-segment section of the last-vertex map on a standard simplex. -/
def lastVertexSection (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ SimplexCategory.sd.obj ⦋n⦌ :=
  (stdSimplex.isoNerve n).hom ≫
    nerveMap (initialSegment n).monotone.functor

@[reassoc]
theorem lastVertexSection_comp (n : ℕ) :
    lastVertexSection.{u} n ≫ subdivisionLastVertex.app ⦋n⦌ = 𝟙 _ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro j
  exact congrArg ULift.down (maximum_initialSegment
    (ULift.up.{u} ((stdSimplex.objEquiv x).toOrderHom j)))

/-- The section in degree n takes the initial-segment section
and then passes to the quotient. -/
def sectionMap (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ subdivisionCollapseQuotient.obj ⦋n⦌ :=
  lastVertexSection n ≫ subdivisionCollapseQuotientMap.app ⦋n⦌

@[reassoc (attr := simp)]
theorem sectionMap_projection (n : ℕ) :
    sectionMap.{u} n ≫ subdivisionQuotientProjection.app ⦋n⦌ = 𝟙 _ := by
  rw [sectionMap, Category.assoc]
  change lastVertexSection n ≫ (subdivisionCollapseQuotientMap ≫ subdivisionQuotientProjection).app
    ⦋n⦌ = 𝟙 _
  rw [subdivisionCollapseQuotientMap_projection, lastVertexSection_comp]

/-- At one, enlarge the set to the initial segment ending at its maximum. -/
def enlargeSet (s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) (t : Fin 2) :
    NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) :=
  if t = 0 then s else initialSegment n (subdivisionMaximum n s)

theorem enlargeSet_mono {s s' : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))}
    {t t' : Fin 2} (hs : s ≤ s') (ht : t ≤ t') : enlargeSet s t ≤ enlargeSet s' t' := by
  unfold enlargeSet
  split <;> split
  · exact hs
  · exact hs.trans (le_initialSegment_maximum _)
  · next hi hj =>
    exact (hi (le_antisymm (le_trans ht (le_of_eq hj)) (Fin.zero_le _))).elim
  · exact (initialSegment n).monotone ((subdivisionMaximum n).monotone hs)

theorem maximum_enlargeSet (s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) (t : Fin 2) :
    subdivisionMaximum n (enlargeSet s t) = subdivisionMaximum n s := by
  unfold enlargeSet
  split
  · rfl
  · exact maximum_initialSegment _

/-- Enlarge exactly the sets in the final block marked by the interval simplex. -/
def enlarge (x : (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌) (t : (Δ[1] : SSet.{u}) _⦋d⦌) :
    (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌ :=
  (show Monotone (fun i ↦ enlargeSet (x.obj i) (t i)) from
    fun _ _ h ↦ enlargeSet_mono (x.map (homOfLE h)).le
      ((stdSimplex.objEquiv t).toOrderHom.monotone h)).functor

/-- The common coordinate survives enlargement. At vertices marked by one
the two new sets coincide because the old maxima agreed. -/
theorem enlarge_collapse {i : Fin (n + 1)} {x y : (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌}
    (h : SubdivisionCollapse i x y) (t : (Δ[1] : SSet.{u}) _⦋d⦌) :
    SubdivisionCollapse i (enlarge x t) (enlarge y t) := by
  intro j
  let s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) := x.obj j
  let r : NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) := y.obj j
  have hm : subdivisionMaximum n s = subdivisionMaximum n r :=
    congrArg ULift.up (congrArg (fun z : (Δ[n] : SSet.{u}) _⦋d⦌ ↦ z j) h.lastVertex_eq)
  change ULift.up i ∈ (enlargeSet s (t j)).finset ∧ ULift.up i ∈ (enlargeSet r (t j)).finset ∧
    ∀ k : Fin (n + 1), i < k → (ULift.up k ∈ (enlargeSet s (t j)).finset ↔
      ULift.up k ∈ (enlargeSet r (t j)).finset)
  unfold enlargeSet
  split
  · exact h j
  · rw [hm]
    have hi := (NonemptyFiniteChains.le_iff _ _).mp (le_initialSegment_maximum r) (h j).2.1
    exact ⟨hi, hi, fun _ _ ↦ Iff.rfl⟩

/-- Pass the enlargement to quotient classes at the given time simplex. -/
def deformClass (q : (obj.{u} n) _⦋d⦌) (t : (Δ[1] : SSet.{u}) _⦋d⦌) : (obj.{u} n) _⦋d⦌ :=
  Quotient.lift (fun x ↦ (mk n).app (op ⦋d⦌) (enlarge x t)) (by
    rintro x y ⟨i, h⟩
    exact mk_eq_iff.mpr ⟨i, enlarge_collapse h t⟩) q

/-- The cylinder map on the quotient. -/
def deformation (n : ℕ) : obj.{u} n ⊗ Δ[1] ⟶ obj n where
  app d := ↾fun p ↦ deformClass p.1 p.2
  naturality d e g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨q, t⟩
    refine Quotient.inductionOn q (fun x ↦ ?_)
    rfl

theorem deformation_zero (n : ℕ) : ι₀ ≫ deformation.{u} n = 𝟙 _ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro q
  refine Quotient.inductionOn q (fun x ↦ ?_)
  apply congrArg ((mk n).app d)
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

theorem deformation_one (n : ℕ) : ι₁ ≫ deformation.{u} n =
    subdivisionQuotientProjection.app ⦋n⦌ ≫ sectionMap n := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro q
  refine Quotient.inductionOn q (fun x ↦ ?_)
  apply congrArg ((mk n).app d)
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The projected simplex does not change during the deformation. -/
theorem deformation_projection (n : ℕ) :
    deformation.{u} n ≫ subdivisionQuotientProjection.app ⦋n⦌ =
      CartesianMonoidalCategory.fst _ _ ≫ subdivisionQuotientProjection.app ⦋n⦌ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨q, t⟩
  refine Quotient.inductionOn q (fun x ↦ ?_)
  apply stdSimplex.ext
  intro j
  exact congrArg ULift.down (maximum_enlargeSet (x.obj j) ((stdSimplex.objEquiv t).toOrderHom j))

/-- The deformation fixes the image of the section throughout. -/
theorem sectionMap_deformation (n : ℕ) :
    (sectionMap.{u} n ▷ Δ[1]) ≫ deformation n =
      CartesianMonoidalCategory.fst _ _ ≫ sectionMap n := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  apply congrArg ((mk n).app d)
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  let k := ULift.up.{u} ((stdSimplex.objEquiv x).toOrderHom i)
  change enlargeSet (initialSegment n k) ((stdSimplex.objEquiv t).toOrderHom i) =
    initialSegment n k
  simp [enlargeSet]

/-- The homotopy runs from the identity to projection followed by the section. -/
def deformationHomotopy (n : ℕ) : SSet.Homotopy (𝟙 (obj.{u} n))
    (subdivisionQuotientProjection.app ⦋n⦌ ≫ sectionMap n) :=
  simplicialHomotopyOfCylinder (deformation n) (deformation_zero n) (deformation_one n)

/-- Each component of the quotient projection is inverted by any functor
that inverts anodyne extensions. -/
theorem isIso_map_projection {E : Type*} [Category* E] (F : SSet.{u} ⥤ E)
    (hF : anodyneExtensions.IsInvertedBy F) (n : ℕ) :
    IsIso (F.map (subdivisionQuotientProjection.app ⦋n⦌)) := by
  refine ⟨⟨F.map (sectionMap n), ?_, ?_⟩⟩
  · rw [← F.map_comp]
    exact (map_eq_of_homotopy_of_inverts_anodyneExtensions F hF
      (deformationHomotopy n)).symm.trans (F.map_id _)
  · rw [← F.map_comp, sectionMap_projection, F.map_id]

end SubdivisionCollapseQuotient

section Realization

variable {M : CosimplicialObject SSet.{u}} (π : M ⟶ SSet.stdSimplex)

/-- Extend a projection of cosimplicial weights to the natural comparison
from realization with those weights to the identity. -/
def simplicialWeightRealizationProjection : SSet.stdSimplex.leftKanExtension M ⟶ 𝟭 SSet.{u} :=
  (SSet.stdSimplex.leftKanExtension M).descOfIsLeftKanExtension
    (SSet.stdSimplex.leftKanExtensionUnit M) (𝟭 _) π

@[reassoc (attr := simp)]
theorem simplicialWeightRealizationProjection_simplex (d : SimplexCategory) :
    (SSet.stdSimplex.leftKanExtensionUnit M).app d ≫
      (simplicialWeightRealizationProjection π).app (SSet.stdSimplex.obj d) = π.app d :=
  (SSet.stdSimplex.leftKanExtension M).descOfIsLeftKanExtension_fac_app
    (SSet.stdSimplex.leftKanExtensionUnit M) (𝟭 _) π d

/-- If Kan replacement inverts the projection on weights, it inverts the
induced realization comparison everywhere. The projection itself supplies
preservation of monomorphisms for the simplex test. -/
theorem isIso_map_simplicialWeightRealizationProjection
    (hπ : ∀ n : ℕ, IsIso (toKanHomotopyCategory.map (π.app ⦋n⦌))) (X : SSet.{u}) :
    IsIso (toKanHomotopyCategory.map ((simplicialWeightRealizationProjection π).app X)) := by
  let adj := CompleteSegalSpaces.simplicialWeightsYonedaAdjunction M
  let : Limits.PreservesColimits (SSet.stdSimplex.leftKanExtension M) :=
    adj.leftAdjoint_preservesColimits
  let : (SSet.stdSimplex.leftKanExtension M).PreservesMonomorphisms :=
    preservesMonomorphisms_of_projection adj (simplicialWeightRealizationProjection π)
  refine (isIso_toKanHomotopyCategory_map_iff_simplex_tests
    (simplicialWeightRealizationProjection π) (fun _ ↦ inferInstance)
    (fun n ↦ inferInstanceAs (Mono (SSet.boundary.{u} n).ι))).mpr ?_ X
  intro n
  let : IsIso (SSet.stdSimplex.leftKanExtensionUnit M) :=
    (SSet.stdSimplex.isPointwiseLeftKanExtensionLeftKanExtensionUnit M).isIso_hom
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map
    ((SSet.stdSimplex.leftKanExtensionUnit M).app ⦋n⦌)), ← CategoryTheory.Functor.map_comp,
    simplicialWeightRealizationProjection_simplex]
  exact hπ n

/-- The quotient model realization projects to every simplicial set by a
map inverted by Kan replacement. -/
theorem isIso_map_subdivisionQuotientRealizationProjection (X : SSet.{u}) :
    IsIso (toKanHomotopyCategory.map
      ((simplicialWeightRealizationProjection subdivisionQuotientProjection).app X)) :=
  isIso_map_simplicialWeightRealizationProjection _
    (SubdivisionCollapseQuotient.isIso_map_projection toKanHomotopyCategory
      (fun _ _ _ h ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions h)) X

end Realization

end

end LeanFormalizations.Quasicategories
