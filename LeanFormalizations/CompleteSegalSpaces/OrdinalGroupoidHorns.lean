module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerve
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.InfinityCosmos.CoherentEndpointPushoutProduct

/-!
# Horns in the ordinal-groupoid weights

The vertical weights in Riehl–Verity, *Elements of ∞-Category Theory*,
Proposition E.2.2(ii), are the nerves of codiscrete finite groupoids.
For a chosen vertex, the union of the other cofaces consists of tuples that
omit some vertex other than the chosen one. Contracting towards the chosen
vertex preserves this condition. The inclusion is therefore a categorical
anodyne extension, using the coherent interval as in Definition 1.1.23.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open CartesianMonoidalCategory (lift)
open SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

private abbrev groupoidSimplex (n : ℕ) := ordinalGroupoidNerve.{u}.obj ⦋n⦌

private abbrev vertexOf {n : ℕ} {d : SimplexCategoryᵒᵖ} (x : (groupoidSimplex.{u} n).obj d)
    (j : Fin (d.unop.len + 1)) : Fin (n + 1) := (x.obj j).as.down

/-- The subcomplex of the ordinal-groupoid weight whose simplices miss some
vertex other than `i`. -/
@[expose]
def ordinalGroupoidHorn (n : ℕ) (i : Fin (n + 1)) :
    (ordinalGroupoidNerve.{u}.obj ⦋n⦌).Subcomplex where
  obj d := { x | ∃ j, j ≠ i ∧ ∀ k : Fin (d.unop.len + 1), (x.obj k).as.down ≠ j }
  map {d e} f := by
    rintro x ⟨j, hji, hx⟩
    exact ⟨j, hji, fun k ↦ hx (f.unop.toOrderHom k)⟩

private def apex {n : ℕ} (i : Fin (n + 1)) : (groupoidSimplex.{u} n) _⦋0⦌ :=
  ComposableArrows.mk₀ (Codiscrete.mk (ULift.up i))

private theorem const_vertexOf {n : ℕ} (i : Fin (n + 1)) {X : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (x : X.obj d) (k : Fin (d.unop.len + 1)) :
    vertexOf ((SSet.const (apex.{u} i)).app d x) k = i := rfl

private def contraction {n : ℕ} (i : Fin (n + 1)) :
    groupoidSimplex.{u} n ⊗ coherentIso.{u} ⟶ groupoidSimplex.{u} n where
  app d := ↾fun x ↦ Codiscrete.functor fun k ↦
    ULift.up (if WalkingIso.equivBool (x.2.obj k) then vertexOf x.1 k else i)
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl)

private theorem contraction_zero {n : ℕ} (i : Fin (n + 1)) :
    lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ contraction.{u} i = SSet.const (apex i) := by
  ext d x
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl)

private theorem contraction_one {n : ℕ} (i : Fin (n + 1)) :
    lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ contraction.{u} i = 𝟙 _ := by
  ext d x
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl)

private theorem contraction_range {n : ℕ} (i : Fin (n + 1)) :
    Subcomplex.range ((ordinalGroupoidHorn n i).ι ▷ coherentIso ≫ contraction.{u} i) ≤
      ordinalGroupoidHorn n i := by
  rintro d _ ⟨⟨⟨x, j, hji, hx⟩, y⟩, rfl⟩
  refine ⟨j, hji, fun k ↦ ?_⟩
  change (if WalkingIso.equivBool (y.obj k) then vertexOf x k else i) ≠ j
  split
  · exact hx k
  · exact Ne.symm hji

private theorem const_mem_horn {n : ℕ} (i : Fin (n + 2)) :
    Subcomplex.range (SSet.const (X := Δ[0]) (apex.{u} i)) ≤ ordinalGroupoidHorn (n + 1) i := by
  rintro d _ ⟨x, rfl⟩
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨j, hj, fun k ↦ (const_vertexOf i d x k).trans_ne hj.symm⟩

private theorem pointProjectionGroupoidSimplex {n : ℕ} (i : Fin (n + 1)) :
    categoricalEquivalences (SSet.stdSimplex.isTerminalObj₀.from (groupoidSimplex.{u} n)) := by
  let p := SSet.stdSimplex.isTerminalObj₀.from (groupoidSimplex.{u} n)
  let s : (Δ[0] : SSet.{u}) ⟶ groupoidSimplex n := SSet.const (apex i)
  have hs : s ≫ p = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  exact (categoricalEquivalences_of_coherentDeformationRetraction hs (contraction i)
    (by rw [contraction_zero, SSet.comp_const]) (contraction_one i)).1

private theorem pointProjectionHorn {n : ℕ} (i : Fin (n + 2)) :
    categoricalEquivalences
      (SSet.stdSimplex.isTerminalObj₀.from (ordinalGroupoidHorn.{u} (n + 1) i : SSet.{u})) := by
  let U := ordinalGroupoidHorn.{u} (n + 1) i
  let p := SSet.stdSimplex.isTerminalObj₀.from (U : SSet.{u})
  let s : (Δ[0] : SSet.{u}) ⟶ (U : SSet.{u}) :=
    Subcomplex.lift (SSet.const (apex i)) (const_mem_horn i)
  let H := Subcomplex.lift (U.ι ▷ coherentIso ≫ contraction i) (contraction_range i)
  have hs : s ≫ p = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine (categoricalEquivalences_of_coherentDeformationRetraction hs H ?_ ?_).1
  · apply (cancel_mono U.ι).1
    dsimp only [H, s]
    rw [Category.assoc, Subcomplex.lift_ι, Category.assoc, Subcomplex.lift_ι, SSet.comp_const]
    rw [← Category.assoc]
    have h : lift (𝟙 (U : SSet.{u})) (SSet.const coherentIso.x₀) ≫ U.ι ▷ coherentIso =
        U.ι ≫ lift (𝟙 _) (SSet.const coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h, Category.assoc, contraction_zero, SSet.comp_const]
  · apply (cancel_mono U.ι).1
    dsimp only [H]
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc]
    have h : lift (𝟙 (U : SSet.{u})) (SSet.const coherentIso.x₁) ≫ U.ι ▷ coherentIso =
        U.ι ≫ lift (𝟙 _) (SSet.const coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h, Category.assoc, contraction_one, Category.comp_id, Category.id_comp]

/-- The inclusion of any positive-dimensional ordinal-groupoid horn is a
categorical anodyne extension. -/
theorem categoricalAnodyneExtensions_ordinalGroupoidHorn {n : ℕ} (i : Fin (n + 2)) :
    categoricalAnodyneExtensions (ordinalGroupoidHorn.{u} (n + 1) i).ι := by
  refine ⟨inferInstance, ?_⟩
  let p := SSet.stdSimplex.isTerminalObj₀.from (groupoidSimplex.{u} (n + 1))
  have h : (ordinalGroupoidHorn.{u} (n + 1) i).ι ≫ p =
      SSet.stdSimplex.isTerminalObj₀.from (ordinalGroupoidHorn.{u} (n + 1) i : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  apply categoricalEquivalences.of_postcomp _ p (pointProjectionGroupoidSimplex i)
  rw [h]
  exact pointProjectionHorn i

/-- The pushout-product of an ordinal-groupoid horn inclusion with a simplicial
monomorphism is categorical anodyne. -/
theorem categoricalAnodyneExtensions_ordinalGroupoidHorn_pushoutProduct
    {K L : SSet.{u}} {f : K ⟶ L} [Mono f] {n : ℕ} (i : Fin (n + 2))
    (sq : (curriedTensor SSet).PushoutObjObj f (ordinalGroupoidHorn (n + 1) i).ι) :
    categoricalAnodyneExtensions sq.ι := by
  refine categoricalAnodyneExtensions_pushoutProduct_of_coherentContraction
    (ordinalGroupoidHorn (n + 1) i) (apex i) (contraction i)
    (contraction_zero i) (contraction_one i) ?_ ?_ sq
  · intro d x
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, hj, fun k ↦ (const_vertexOf i d x k).trans_ne hj.symm⟩
  · intro d a b ha
    exact contraction_range i d ⟨(⟨a, ha⟩, b), rfl⟩

-- An outer ordinal-groupoid two-horn and the ordinary boundary of the walking arrow.
example : categoricalAnodyneExtensions
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{0}) (boundary 1).ι
      (ordinalGroupoidHorn 2 0).ι).ι :=
  categoricalAnodyneExtensions_ordinalGroupoidHorn_pushoutProduct 0 _

private theorem mem_face_range_iff {n : ℕ} (j : Fin (n + 2)) {d : SimplexCategoryᵒᵖ}
    (x : (groupoidSimplex.{u} (n + 1)).obj d) :
    x ∈ (Subcomplex.range (ordinalGroupoidNerve.{u}.map (SimplexCategory.δ j))).obj d ↔
      ∀ k : Fin (d.unop.len + 1), vertexOf x k ≠ j := by
  constructor
  · rintro ⟨y, rfl⟩ k
    exact j.succAbove_ne (vertexOf y k)
  · intro h
    choose f hf using fun k ↦ Fin.exists_succAbove_eq (h k)
    refine ⟨Codiscrete.functor (fun k ↦ ULift.up (f k)), ?_⟩
    refine CategoryTheory.Functor.ext (fun k ↦ ?_)
    exact congrArg (fun v ↦ Codiscrete.mk (ULift.up v)) (hf k)

/-- The tuple condition cuts out precisely the union of the coface images with
indices distinct from `i`. -/
theorem ordinalGroupoidHorn_eq_iSup_faces {n : ℕ} (i : Fin (n + 2)) :
    ordinalGroupoidHorn.{u} (n + 1) i =
      ⨆ j : ({i}ᶜ : Set (Fin (n + 2))),
        Subcomplex.range (ordinalGroupoidNerve.{u}.map (SimplexCategory.δ j.1)) := by
  ext d x
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, mem_face_range_iff]
  exact ⟨fun ⟨j, hji, hx⟩ ↦ ⟨⟨j, hji⟩, hx⟩, fun ⟨j, hx⟩ ↦ ⟨j, j.2, hx⟩⟩

private def faceTestEdge (a b : Fin 3) : (groupoidSimplex.{0} 2) _⦋1⦌ :=
  Codiscrete.functor (fun k ↦ ULift.up (if k = 0 then a else b))

-- In dimension two, the middle horn contains one edge and misses the opposite edge.
example :
    faceTestEdge 0 1 ∈ (ordinalGroupoidHorn.{0} 2 1).obj (op ⦋1⦌) ∧
      faceTestEdge 0 2 ∉ (ordinalGroupoidHorn.{0} 2 1).obj (op ⦋1⦌) := by
  change (∃ j : Fin 3, j ≠ 1 ∧ ∀ k : Fin 2, vertexOf (faceTestEdge 0 1) k ≠ j) ∧
    ¬ (∃ j : Fin 3, j ≠ 1 ∧ ∀ k : Fin 2, vertexOf (faceTestEdge 0 2) k ≠ j)
  decide

end LeanFormalizations.CompleteSegalSpaces
