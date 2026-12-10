module

public import LeanFormalizations.InfinityCosmos.LeibnizCotensor
public import LeanFormalizations.Quasicategories.CoherentCylinder
public import LeanFormalizations.Quasicategories.CategoricalProducts

/-!
# Pushout-products with the coherent source inclusion

The coherent interval contraction restricts to the union of the horizontal
subcomplex times the interval and the whole horizontal simplicial set times
the source vertex. Both this union and the whole cylinder project to the
horizontal simplicial set by categorical equivalences.

This is the categorical-anodyne input to the lifting result of Riehl–Verity,
*Elements of ∞-Category Theory*, Proposition D.5.2(i). The relative contraction
uses the endpoint homotopy of Lemma D.5.3. The same argument applies to any
subcomplex preserved by the contraction and containing its chosen vertex.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace SSet

private abbrev coherentSource : coherentIso.{u}.Subcomplex :=
  Subcomplex.range coherentIso.sourceInclusion

private theorem coherentSource_mem_const {X : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (x : X.obj d) :
    (SSet.const (X := X) coherentIso.x₀).app d x ∈ coherentSource.obj d := by
  let toPoint := SSet.stdSimplex.isTerminalObj₀.from X
  refine ⟨toPoint.app d x, ?_⟩
  have h : toPoint ≫ coherentIso.sourceInclusion = SSet.const coherentIso.x₀ := by
    rw [coherentIso.sourceInclusion_eq_const, SSet.comp_const]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) x

private theorem coherentSource_mem_contraction (d : SimplexCategoryᵒᵖ)
    {a : coherentIso.{u}.obj d} (b : coherentIso.{u}.obj d) (ha : a ∈ coherentSource.obj d) :
    coherentIso.sourceContraction.app d (a, b) ∈ coherentSource.obj d := by
  obtain ⟨x, rfl⟩ := ha
  have hx : coherentIso.sourceInclusion.app d x =
      (SSet.const (X := coherentIso) coherentIso.x₀).app d b := by
    rw [coherentIso.sourceInclusion_eq_const]
    rfl
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app coherentIso.sourceContraction_equations.2.2 d) b
  change coherentIso.sourceContraction.app d
    ((SSet.const (X := coherentIso) coherentIso.x₀).app d b, b) =
      (SSet.const (X := coherentIso) coherentIso.x₀).app d b at h
  rw [hx, h]
  exact coherentSource_mem_const d b

private theorem categoricalEquivalence_unionOfCoherentContraction
    {L W : SSet.{u}} (S : L.Subcomplex) (T : W.Subcomplex) (v : W _⦋0⦌)
    (D : W ⊗ coherentIso.{u} ⟶ W)
    (hstart : lift (𝟙 W) (SSet.const coherentIso.x₀) ≫ D = SSet.const v)
    (hend : lift (𝟙 W) (SSet.const coherentIso.x₁) ≫ D = 𝟙 W)
    (apex : ∀ d, ∀ x : L.obj d, (SSet.const v).app d x ∈ T.obj d)
    (restriction : ∀ d (a : W.obj d) (b : coherentIso.{u}.obj d),
      a ∈ T.obj d → D.app d (a, b) ∈ T.obj d) :
    categoricalEquivalences (S.unionProd T).ι := by
  let U := S.unionProd T
  let r := U.ι ≫ fst L W
  let j₀ : L ⟶ L ⊗ W := lift (𝟙 L) (SSet.const v)
  have range_j₀ : Subcomplex.range j₀ ≤ U := by
    rintro d _ ⟨x, rfl⟩
    exact (Subcomplex.mem_unionProd_iff S T _).2
      (Or.inl (apex d x))
  let s := Subcomplex.lift j₀ range_j₀
  let H₀ : (U : SSet.{u}) ⊗ coherentIso ⟶ L ⊗ W :=
    lift (fst _ _ ≫ r) (lift (fst _ _ ≫ U.ι ≫ snd _ _) (snd _ _) ≫
      D)
  have range_H₀ : Subcomplex.range H₀ ≤ U := by
    rintro d _ ⟨⟨⟨⟨x, a⟩, hxa⟩, b⟩, rfl⟩
    apply (Subcomplex.mem_unionProd_iff S T _).2
    obtain ha | hx := (Subcomplex.mem_unionProd_iff S T (x, a)).1 hxa
    · exact Or.inl (restriction d a b ha)
    · exact Or.inr hx
  let H := Subcomplex.lift H₀ range_H₀
  have hs : s ≫ r = 𝟙 L := by
    simp [s, r, j₀]
  have h₀ : lift (𝟙 (U : SSet.{u})) (SSet.const coherentIso.x₀) ≫ H = r ≫ s := by
    apply (cancel_mono U.ι).1
    apply CartesianMonoidalCategory.hom_ext
    · simp [H, H₀, s, j₀]
    · simp only [H, H₀, s, j₀, Category.assoc, Subcomplex.lift_ι,
        CartesianMonoidalCategory.lift_snd, SSet.comp_const]
      have h := congrArg (fun k ↦ (U.ι ≫ snd L W) ≫ k)
        hstart
      simpa only [CartesianMonoidalCategory.comp_lift_assoc,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd,
        Category.comp_id, Category.id_comp, SSet.comp_const] using h
  have h₁ : lift (𝟙 (U : SSet.{u})) (SSet.const coherentIso.x₁) ≫ H = 𝟙 _ := by
    apply (cancel_mono U.ι).1
    apply CartesianMonoidalCategory.hom_ext
    · simp [H, H₀, r]
    · simp only [H, H₀, Category.assoc, Subcomplex.lift_ι,
        CartesianMonoidalCategory.lift_snd, Category.id_comp]
      have h := congrArg (fun k ↦ (U.ι ≫ snd L W) ≫ k)
        hend
      simpa only [CartesianMonoidalCategory.comp_lift_assoc,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd,
        Category.comp_id, Category.id_comp, SSet.comp_const] using h
  let p := SSet.stdSimplex.isTerminalObj₀.from W
  let q : (Δ[0] : SSet.{u}) ⟶ W := SSet.const v
  have hq : q ≫ p = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hp : categoricalEquivalences p :=
    (categoricalEquivalences_of_coherentDeformationRetraction hq D
      (by rw [hstart, SSet.comp_const]) hend).1
  let : IsIso (CartesianMonoidalCategory.isTerminalTensorUnit.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀
      CartesianMonoidalCategory.isTerminalTensorUnit _
  have hFst : IsIso (fst L (Δ[0] : SSet.{u})) := by
    rw [CartesianMonoidalCategory.fst_def]
    change IsIso ((tensorLeft L).map (CartesianMonoidalCategory.isTerminalTensorUnit.from
      (Δ[0] : SSet.{u})) ≫ (ρ_ L).hom)
    infer_instance
  have hFstEq := categoricalEquivalences.comp_mem _ _
    (hp.whiskerLeft L) (categoricalEquivalences.of_isIso (fst L (Δ[0] : SSet.{u})))
  rw [CartesianMonoidalCategory.whiskerLeft_fst] at hFstEq
  exact categoricalEquivalences.of_postcomp U.ι (fst L W) hFstEq
    (categoricalEquivalences_of_coherentDeformationRetraction hs H h₀ h₁).1


/-- If a simplicial weight contracts coherently to a vertex of a subcomplex,
through a contraction preserving that subcomplex, then its inclusion has
categorically anodyne pushout-products with simplicial monomorphisms. -/
theorem categoricalAnodyneExtensions_pushoutProduct_of_coherentContraction
    {K L W : SSet.{u}} {f : K ⟶ L} [Mono f] (T : W.Subcomplex)
    (v : W _⦋0⦌) (D : W ⊗ coherentIso.{u} ⟶ W)
    (hstart : lift (𝟙 W) (SSet.const coherentIso.x₀) ≫ D = SSet.const v)
    (hend : lift (𝟙 W) (SSet.const coherentIso.x₁) ≫ D = 𝟙 W)
    (apex : ∀ d, ∀ x : L.obj d, (SSet.const v).app d x ∈ T.obj d)
    (restriction : ∀ d (a : W.obj d) (b : coherentIso.{u}.obj d),
      a ∈ T.obj d → D.app d (a, b) ∈ T.obj d)
    (sq : (curriedTensor SSet).PushoutObjObj f T.ι) :
    categoricalAnodyneExtensions sq.ι := by
  refine ⟨mono_pushoutProduct sq, ?_⟩
  apply (categoricalEquivalences.arrow_mk_iso_iff (pushoutProductRangeIso sq)).2
  rw [show Subcomplex.range T.ι = T from Subfunctor.range_ι T]
  exact categoricalEquivalence_unionOfCoherentContraction
      (Subcomplex.range f) T v D hstart hend apex restriction

/-- The pushout-product of a simplicial monomorphism with the coherent source
inclusion is a categorical anodyne extension. -/
theorem categoricalAnodyneExtensions_coherentSource_pushoutProduct {K L : SSet.{u}}
    {i : K ⟶ L} [Mono i]
    (sq : (curriedTensor SSet).PushoutObjObj i coherentIso.sourceInclusion.{u}) :
    categoricalAnodyneExtensions sq.ι := by
  let toPoint := SSet.stdSimplex.isTerminalObj₀.from coherentIso.{u}
  let : Mono coherentIso.sourceInclusion.{u} := mono_of_mono_fac
    (show coherentIso.sourceInclusion ≫ toPoint = 𝟙 _ from
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨mono_pushoutProduct sq, ?_⟩
  exact (categoricalEquivalences.arrow_mk_iso_iff (pushoutProductRangeIso sq)).2
    (categoricalEquivalence_unionOfCoherentContraction (Subcomplex.range i) coherentSource
      coherentIso.x₀ coherentIso.sourceContraction
      coherentIso.sourceContraction_equations.1 coherentIso.sourceContraction_equations.2.1
      (fun d x ↦ coherentSource_mem_const d x)
      (fun d _ b ha ↦ coherentSource_mem_contraction d b ha))

example : categoricalAnodyneExtensions
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) (boundary.{u} 1).ι
      coherentIso.sourceInclusion.{u}).ι :=
  categoricalAnodyneExtensions_coherentSource_pushoutProduct _

end SSet
