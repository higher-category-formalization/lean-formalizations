module

public import LeanFormalizations.CompleteSegalSpaces.Reedy
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.CategoryTheory.Limits.Shapes.Images

/-!
# The matching map prescribed by lower-degree components

A simplex of the boundary of Δ[n] can have domain of arbitrarily high
degree. Its image has degree strictly below n. Apply the lower component
at this image and use the two maps of the image factorization to change
degrees.

This constructs the matching side of the Reedy extension step of
Riehl–Verity, *Elements of ∞-Category Theory*, C.5.4(ii) and C.5.5–6,
for the comparison in E.2.2.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

variable {B Z W : SimplicialObject SSet.{u}} {n m : ℕ} {d e : SimplexCategoryᵒᵖ}

/-- An ordinal operator with strictly lower domain defines a boundary simplex. -/
def boundarySimplexOfLT (hm : m < n) (θ : ⦋m⦌ ⟶ ⦋n⦌) : (∂Δ[n] : SSet.{u}) _⦋m⦌ :=
  ⟨SSet.stdSimplex.objEquiv.symm θ, by rw [SSet.boundary_obj_eq_univ m n hm]; trivial⟩

/-- The image of every boundary simplex has strictly lower degree, including
when the domain has degree at least that of the ambient simplex. -/
theorem boundarySimplex_image_len_lt (θ : (∂Δ[n] : SSet.{u}).obj d) :
    (image (SSet.stdSimplex.objEquiv θ.val)).len < n := by
  let a := SSet.stdSimplex.objEquiv θ.val
  have hne : ¬ Epi a := by
    intro ha
    obtain ⟨i, hi⟩ := (SSet.mem_boundary_iff_notMem_range (d := d.unop.len) θ.val).1 θ.property
    exact hi ((SimplexCategory.epi_iff_surjective.mp ha) i)
  apply SimplexCategory.len_lt_of_mono (image.ι a)
  intro h
  let : IsIso (image.ι a) :=
    (SimplexCategory.isIso_iff_of_mono _).2 (congrArg SimplexCategory.len h.symm)
  exact hne (by rw [← image.fac a]; infer_instance)

/-- Evaluate a boundary-weighted matching object at an actual boundary simplex. -/
def matchingEvaluation (Z : SimplicialObject SSet.{u}) (θ : (∂Δ[n] : SSet.{u}).obj d) :
    matchingObject Z n ⟶ Z.obj d where
  app _ := ↾fun a ↦ a.app d θ
  naturality _ _ _ := rfl

/-- Evaluation of a matching map is restriction along the ordinal operator. -/
@[reassoc]
theorem matchingMap_evaluation (Z : SimplicialObject SSet.{u})
    (θ : (∂Δ[n] : SSet.{u}).obj d) :
    matchingMap Z n ≫ matchingEvaluation Z θ = Z.map (SSet.stdSimplex.objEquiv θ.val).op :=
  rfl

/-- Evaluation commutes with a map of simplicial spaces. -/
@[reassoc]
theorem matchingEvaluation_natural (p : Z ⟶ W) (θ : (∂Δ[n] : SSet.{u}).obj d) :
    horizontalWeightedLimitMap p ∂Δ[n] ≫ matchingEvaluation W θ =
      matchingEvaluation Z θ ≫ p.app d := rfl

/-- Evaluation is natural in the boundary simplex. -/
theorem matchingEvaluation_map (Z : SimplicialObject SSet.{u}) (α : d ⟶ e)
    (θ : (∂Δ[n] : SSet.{u}).obj d) :
    matchingEvaluation Z ((∂Δ[n] : SSet.{u}).map α θ) =
      matchingEvaluation Z θ ≫ Z.map α := by
  apply NatTrans.ext
  funext t
  apply ConcreteCategory.hom_ext
  intro a
  exact (show (∂Δ[n] : SSet.{u}) ⟶ horizontalColumn Z t from a).naturality_apply α θ

/-- Lower-degree evaluations jointly detect equality of maps into a matching
object. In degree zero there are no tests. -/
theorem matchingObject_hom_ext {T : SSet.{u}} {g h : T ⟶ matchingObject Z n}
    (H : ∀ (k : ℕ) (hk : k < n) (θ : ⦋k⦌ ⟶ ⦋n⦌),
      g ≫ matchingEvaluation Z (boundarySimplexOfLT hk θ) =
        h ≫ matchingEvaluation Z (boundarySimplexOfLT hk θ)) :
    g = h := by
  have he {t : SimplexCategoryᵒᵖ} (θ : (∂Δ[n] : SSet.{u}).obj t) :
      g ≫ matchingEvaluation Z θ = h ≫ matchingEvaluation Z θ := by
    let a := SSet.stdSimplex.objEquiv θ.val
    let y := boundarySimplexOfLT.{u} (boundarySimplex_image_len_lt θ) (image.ι a)
    have eq : (∂Δ[n] : SSet.{u}).map (factorThruImage a).op y = θ :=
      Subtype.ext (SSet.stdSimplex.objEquiv.injective (image.fac a))
    rw [← eq, matchingEvaluation_map, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ Z.map (factorThruImage a).op) (H _ _ (image.ι a))
  apply NatTrans.ext
  funext t
  apply ConcreteCategory.hom_ext
  intro x
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro θ
  exact congrArg (fun p ↦ p.app t x) (he θ)

/-- Components of a simplicial-space map strictly below degree `n`,
natural for all operators between those degrees. -/
structure LowerDegreeMap (B Z : SimplicialObject SSet.{u}) (n : ℕ) where
  app (k : SimplexCategory) (hk : k.len < n) : B.obj (op k) ⟶ Z.obj (op k)
  naturality {k j : SimplexCategory} (hk : k.len < n) (hj : j.len < n) (θ : k ⟶ j) :
    B.map θ.op ≫ app k hk = app j hj ≫ Z.map θ.op

namespace LowerDegreeMap

variable (l : LowerDegreeMap B Z n)

private noncomputable def value (θ : (∂Δ[n] : SSet.{u}).obj d) :
    B.obj (op ⦋n⦌) ⟶ Z.obj d :=
  let a := SSet.stdSimplex.objEquiv θ.val
  B.map (image.ι a).op ≫ l.app (image a) (boundarySimplex_image_len_lt θ) ≫
    Z.map (factorThruImage a).op

private theorem value_map (α : d ⟶ e) (θ : (∂Δ[n] : SSet.{u}).obj d) :
    l.value ((∂Δ[n] : SSet.{u}).map α θ) = l.value θ ≫ Z.map α := by
  let a := SSet.stdSimplex.objEquiv θ.val
  have h : (image a).len < n := boundarySimplex_image_len_lt θ
  have h' : (image (α.unop ≫ a)).len < n :=
    boundarySimplex_image_len_lt ((∂Δ[n] : SSet.{u}).map α θ)
  have hn := l.naturality h' h (image.preComp α.unop a)
  change B.map (image.ι (α.unop ≫ a)).op ≫ l.app _ h' ≫
    Z.map (factorThruImage (α.unop ≫ a)).op =
      (B.map (image.ι a).op ≫ l.app _ h ≫ Z.map (factorThruImage a).op) ≫ Z.map α
  rw [← image.preComp_ι, op_comp, B.map_comp, Category.assoc, reassoc_of% hn,
    ← Z.map_comp, ← op_comp, image.factorThruImage_preComp, op_comp, Z.map_comp,
    Category.assoc, Category.assoc]
  rfl

private noncomputable def boundaryAt (t : SimplexCategoryᵒᵖ) (x : (B.obj (op ⦋n⦌)).obj t) :
    (∂Δ[n] : SSet.{u}) ⟶ horizontalColumn Z t where
  app d := ↾fun θ ↦ (l.value θ).app t x
  naturality d e α := by
    apply ConcreteCategory.hom_ext
    intro θ
    exact congrArg (fun p ↦ p.app t x) (l.value_map α θ)

/-- The actual boundary-weighted matching map prescribed by lower components. -/
@[no_expose] noncomputable def toMatching : B.obj (op ⦋n⦌) ⟶ matchingObject Z n where
  app t := ↾fun x ↦ l.boundaryAt t x
  naturality t t' β := by
    apply ConcreteCategory.hom_ext
    intro x
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro θ
    exact (l.value θ).naturality_apply β x

/-- Evaluation at any boundary simplex uses the canonical epi–mono image
factorization, including for simplices of domain degree at least `n`. -/
theorem toMatching_evaluation (θ : (∂Δ[n] : SSet.{u}).obj d) :
    let a := SSet.stdSimplex.objEquiv θ.val
    l.toMatching ≫ matchingEvaluation Z θ =
      B.map (image.ι a).op ≫ l.app (image a) (boundarySimplex_image_len_lt θ) ≫
        Z.map (factorThruImage a).op := by
  apply NatTrans.ext
  funext t
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- With a lower-degree domain, evaluation simply restricts in the source
and applies that degree's component. -/
theorem toMatching_evaluation_of_lt (hm : m < n) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    l.toMatching ≫ matchingEvaluation Z (boundarySimplexOfLT hm θ) =
      B.map θ.op ≫ l.app ⦋m⦌ hm := by
  have h : (image θ).len < n := boundarySimplex_image_len_lt (boundarySimplexOfLT.{u} hm θ)
  change B.map (image.ι θ).op ≫ l.app _ h ≫ Z.map (factorThruImage θ).op = _
  rw [← l.naturality hm h (factorThruImage θ), ← Category.assoc, ← B.map_comp, ← op_comp, image.fac]

/-- Any factorization through a lower degree gives the same evaluation,
without requiring either factor to be monic or epic. -/
theorem toMatching_evaluation_of_factor (θ : (∂Δ[n] : SSet.{u}).obj d)
    (hm : m < n) (q : d.unop ⟶ ⦋m⦌) (j : ⦋m⦌ ⟶ ⦋n⦌)
    (h : q ≫ j = SSet.stdSimplex.objEquiv θ.val) :
    l.toMatching ≫ matchingEvaluation Z θ =
      B.map j.op ≫ l.app ⦋m⦌ hm ≫ Z.map q.op := by
  have eq : (∂Δ[n] : SSet.{u}).map q.op (boundarySimplexOfLT hm j) = θ :=
    Subtype.ext (SSet.stdSimplex.objEquiv.injective h)
  rw [← eq, matchingEvaluation_map, ← Category.assoc, toMatching_evaluation_of_lt, Category.assoc]

/-- The prescribed matching map has the given lower components on every face. -/
theorem toMatching_face (l : LowerDegreeMap B Z (n + 1)) (i : Fin (n + 2)) :
    l.toMatching ≫ matchingEvaluation Z
        (boundarySimplexOfLT (Nat.lt_succ_self n) (SimplexCategory.δ i)) =
      B.δ i ≫ l.app ⦋n⦌ (Nat.lt_succ_self n) :=
  l.toMatching_evaluation_of_lt _ _

/-- The empty boundary gives the unique map into the terminal matching object. -/
theorem toMatching_zero (l : LowerDegreeMap B Z 0) :
    l.toMatching = (matchingObjectZeroTerminal Z).from (B.obj (op ⦋0⦌)) :=
  (matchingObjectZeroTerminal Z).hom_ext _ _

variable (p : Z ⟶ W) (b : B ⟶ W)
  (hp : ∀ (k : SimplexCategory) (hk : k.len < n), l.app k hk ≫ p.app (op k) = b.app (op k))

include hp in
/-- The prescribed boundary and the given simplex agree in the target
whenever the lower components lie over the given map. -/
theorem toMatching_comp :
    l.toMatching ≫ horizontalWeightedLimitMap p ∂Δ[n] =
      b.app (op ⦋n⦌) ≫ matchingMap W n := by
  apply matchingObject_hom_ext
  intro k hk θ
  rw [Category.assoc, matchingEvaluation_natural, ← Category.assoc, toMatching_evaluation_of_lt,
    Category.assoc, hp, Category.assoc, matchingMap_evaluation]
  exact b.naturality θ.op

/-- The prescribed boundary paired with the given simplex in the relative
matching object used by `relativeMatchingMap`. -/
noncomputable def toRelativeMatching : B.obj (op ⦋n⦌) ⟶ relativeMatchingObject p n :=
  pullback.lift l.toMatching (b.app (op ⦋n⦌)) (l.toMatching_comp p b hp)

@[reassoc (attr := simp)]
theorem toRelativeMatching_fst :
    l.toRelativeMatching p b hp ≫ pullback.fst _ _ = l.toMatching :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem toRelativeMatching_snd :
    l.toRelativeMatching p b hp ≫ pullback.snd _ _ = b.app (op ⦋n⦌) :=
  pullback.lift_snd _ _ _

-- The simplex 0022 on the long edge of the triangle has domain degree
-- three and image degree one. Evaluation uses the edge component.
example (l : LowerDegreeMap B Z 2) :
    let q := SimplexCategory.σ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)
    let j := SimplexCategory.δ (1 : Fin 3)
    let θ := (∂Δ[2] : SSet.{u}).map q.op (boundarySimplexOfLT (by decide : 1 < 2) j)
    θ.val 0 = 0 ∧ θ.val 1 = 0 ∧ θ.val 2 = 2 ∧ θ.val 3 = 2 ∧
      (image (SSet.stdSimplex.objEquiv θ.val)).len = 1 ∧
      l.toMatching ≫ matchingEvaluation Z θ = B.δ 1 ≫ l.app ⦋1⦌ (by decide) ≫ Z.map q.op := by
  intro q j θ
  have h : q ≫ j = SSet.stdSimplex.objEquiv θ.val := rfl
  refine ⟨rfl, rfl, rfl, rfl, ?_, l.toMatching_evaluation_of_factor θ (by decide : 1 < 2) q j h⟩
  have ht := boundarySimplex_image_len_lt θ
  refine Nat.le_antisymm (Nat.le_of_lt_succ ht) ?_
  obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi q
  let a := SSet.stdSimplex.objEquiv θ.val
  have hs : (s.section_ ≫ factorThruImage a) ≫ image.ι a = j := by
    rw [Category.assoc, image.fac, show a = q ≫ j from h.symm, ← Category.assoc, s.id,
      Category.id_comp]
  let : Mono (s.section_ ≫ factorThruImage a) := mono_of_mono_fac hs
  exact SimplexCategory.len_le_of_mono (s.section_ ≫ factorThruImage a)

end LowerDegreeMap

end LeanFormalizations.CompleteSegalSpaces
