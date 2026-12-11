module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerve
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.InfinityCosmos.CoherentEndpointPushoutProduct

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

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
open CartesianMonoidalCategory (fst snd lift)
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

/-- The initial vertex of the standard interval is the first one-horn inclusion. -/
theorem anodyneExtensions_initialVertexStdSimplexOne :
    anodyneExtensions (stdSimplex.δ.{u} (1 : Fin 2)) := by
  have hhorn : horn.{u} 1 (0 : Fin 2) = stdSimplex.face {(1 : Fin 2)}ᶜ := by
    apply le_antisymm _ (face_le_horn 1 0 (by decide))
    rw [horn_eq_iSup]
    apply iSup_le
    intro k
    obtain ⟨k, hk⟩ := k
    fin_cases k
    · exact (hk rfl).elim
    · exact le_rfl
  let e : (stdSimplex.face.{u} {(1 : Fin 2)}ᶜ : SSet.{u}) ≅ (horn 1 (0 : Fin 2) : SSet.{u}) :=
    ⟨Subcomplex.homOfLE hhorn.ge, Subcomplex.homOfLE hhorn.le, rfl, rfl⟩
  apply (anodyneExtensions.arrow_mk_iso_iff
    (Arrow.isoMk ((stdSimplex.faceSingletonComplIso 1) ≪≫ e) (Iso.refl _) ?_)).2
  · exact anodyneExtensions.horn_ι 0
  · change ((stdSimplex.faceSingletonComplIso 1).hom ≫
      Subcomplex.homOfLE hhorn.ge) ≫ (horn 1 (0 : Fin 2)).ι =
        stdSimplex.δ (1 : Fin 2) ≫ 𝟙 _
    rw [Category.assoc, Subcomplex.homOfLE_ι, stdSimplex.faceSingletonComplIso_hom_ι, Category.comp_id]

/-- Compatible homotopies make the monomorphism a retract of its pushout-product with
the initial endpoint of the standard interval, hence an ordinary anodyne extension. -/
theorem anodyneExtensions_of_compatible_deformation
    {A X : SSet.{u}} {f : A ⟶ X} [Mono f] (r : X ⟶ A)
    (H : X ⊗ Δ[1] ⟶ X) (G : A ⊗ Δ[1] ⟶ A)
    (h₀ : ι₀ (X := X) ≫ H = r ≫ f)
    (h₁ : ι₁ (X := X) ≫ H = 𝟙 X)
    (g₀ : ι₀ (X := A) ≫ G = f ≫ r)
    (g₁ : ι₁ (X := A) ≫ G = 𝟙 A)
    (comm : (f ▷ (Δ[1] : SSet.{u})) ≫ H = G ≫ f) :
    anodyneExtensions f := by
  have hj := anodyneExtensions_initialVertexStdSimplexOne.{u}
  let j := stdSimplex.δ.{u} (1 : Fin 2)
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) f j
  have first_eq (Y : SSet.{u}) :
      (Y ◁ j) = fst Y Δ[0] ≫ ι₀ (X := Y) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [j, stdSimplex.δ_one_eq_const]
  have push : anodyneExtensions sq.ι :=
    anodyneExtensions_pushoutObjObjι sq hj
  let q : sq.pt ⟶ A := sq.isPushout.desc (fst X Δ[0] ≫ r) G (by
    change (f ▷ (Δ[0] : SSet.{u})) ≫ fst X Δ[0] ≫ r = (A ◁ j) ≫ G
    rw [first_eq A, Category.assoc, g₀]
    simp)
  let introArrow : Arrow.mk f ⟶ Arrow.mk sq.ι :=
    Arrow.homMk (ι₁ (X := A) ≫ sq.inr) (ι₁ (X := X)) (by
      change (ι₁ (X := A) ≫ sq.inr) ≫ sq.ι = f ≫ ι₁ (X := X)
      rw [Category.assoc, sq.inr_ι]
      exact ι₁_comp f)
  let projArrow : Arrow.mk sq.ι ⟶ Arrow.mk f :=
    Arrow.homMk q H (by
      change q ≫ f = sq.ι ≫ H
      apply sq.hom_ext
      · dsimp only [q]
        rw [sq.isPushout.inl_desc_assoc, sq.inl_ι_assoc]
        change (fst X Δ[0] ≫ r) ≫ f = (X ◁ j) ≫ H
        rw [first_eq X, Category.assoc, Category.assoc, h₀]
      · dsimp only [q]
        rw [sq.isPushout.inr_desc_assoc, sq.inr_ι_assoc]
        exact comm.symm)
  refine MorphismProperty.of_retract ⟨introArrow, projArrow, ?_⟩ push
  apply Arrow.hom_ext
  · change (ι₁ (X := A) ≫ sq.inr) ≫ q = 𝟙 A
    rw [Category.assoc, sq.isPushout.inr_desc, g₁]
  · exact h₁

/-- The ordinal-groupoid horn inclusion also has the left lifting property
against ordinary Kan fibrations. -/
theorem anodyneExtensions_ordinalGroupoidHorn {n : ℕ} (i : Fin (n + 2)) :
    anodyneExtensions (ordinalGroupoidHorn.{u} (n + 1) i).ι := by
  let W := groupoidSimplex.{u} (n + 1)
  let T := ordinalGroupoidHorn.{u} (n + 1) i
  let P := yonedaEquiv.symm coherentIso.hom.{u}.edge
  let r : W ⟶ (T : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.from W ≫
      Subcomplex.lift (SSet.const (apex i)) (const_mem_horn i)
  let H : W ⊗ Δ[1] ⟶ W := (W ◁ P) ≫ contraction i
  let G : (T : SSet.{u}) ⊗ Δ[1] ⟶ (T : SSet.{u}) :=
    ((T : SSet.{u}) ◁ P) ≫ Subcomplex.lift (T.ι ▷ coherentIso ≫ contraction i)
      (contraction_range i)
  have compat : T.ι ▷ (Δ[1] : SSet.{u}) ≫ H = G ≫ T.ι := by
    dsimp only [H, G]
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, ← Category.assoc,
      whisker_exchange]
  have switchVertex (X : SSet.{u}) (k : Fin 2) :
      lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫ X ◁ P =
        lift (𝟙 X) (SSet.const (if k = 0 then coherentIso.x₀ else coherentIso.x₁)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd_assoc, const_comp]
      fin_cases k <;> rfl
  have hs : ι₀ (X := W) ≫ H = r ≫ T.ι := by
    dsimp only [H, r]
    rw [← Category.assoc, show ι₀ (X := W) =
        lift (𝟙 W) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) from rfl,
      switchVertex W 0, ite_eq_left rfl, contraction_zero, Category.assoc, Subcomplex.lift_ι,
      SSet.comp_const]
  have ht : ι₁ (X := W) ≫ H = 𝟙 W := by
    dsimp only [H]
    rw [← Category.assoc, show ι₁ (X := W) =
        lift (𝟙 W) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) from rfl,
      switchVertex W 1, ite_eq_right (by decide), contraction_one]
  apply anodyneExtensions_of_compatible_deformation r H G hs ht _ _ compat
  · apply (cancel_mono T.ι).1
    rw [Category.assoc, ← compat, ← Category.assoc, ι₀_comp T.ι, Category.assoc, hs, ← Category.assoc]
  · apply (cancel_mono T.ι).1
    rw [Category.assoc, ← compat, ← Category.assoc, ι₁_comp T.ι, Category.assoc, ht,
      Category.comp_id, Category.id_comp]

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
