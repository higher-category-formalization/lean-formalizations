module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveRowZero
public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveVerticalNaturality
public import LeanFormalizations.CompleteSegalSpaces.Finality
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Coherent homotopies between maps of coherent nerves

In the bidegree formula of Riehl–Verity, *Elements of ∞-Category Theory*,
Proposition E.2.2(ii), the two projections of each ordinal-groupoid weight
are homotopic along the walking isomorphism of Definition 1.1.23. The
homotopy varies naturally with both inputs and with the ordinal.

Apply a map of coherent nerves to this family, then evaluate on the
diagonal. This gives a bisimplicial homotopy from the nerve of its
zero-row map to the given map.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- Interpolate between two variable points of the same ordinal groupoid.
The time coordinate chooses a point independently at each vertex. -/
@[expose]
def ordinalGroupoidInterpolation (n : SimplexCategory) :
    (ordinalGroupoidNerve.{u}.obj n ⊗ ordinalGroupoidNerve.obj n) ⊗ SSet.coherentIso ⟶
      ordinalGroupoidNerve.obj n where
  app d := ↾fun x ↦ Codiscrete.functor fun k ↦
    if WalkingIso.equivBool (x.2.obj k) then (x.1.2.obj k).as else (x.1.1.obj k).as
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl)

/-- The interpolation begins at the first projection. -/
theorem ordinalGroupoidInterpolation_source (n : SimplexCategory) :
    lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ ordinalGroupoidInterpolation.{u} n =
      fst _ _ := by
  ext d x
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl)

/-- The interpolation ends at the second projection. -/
theorem ordinalGroupoidInterpolation_target (n : SimplexCategory) :
    lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ ordinalGroupoidInterpolation.{u} n =
      snd _ _ := by
  ext d x
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl)

/-- Interpolation commutes with every ordinal operator in both variables. -/
theorem ordinalGroupoidInterpolation_natural {m n : SimplexCategory} (θ : m ⟶ n) :
    (ordinalGroupoidNerve.{u}.map θ ⊗ₘ ordinalGroupoidNerve.map θ) ▷ SSet.coherentIso ≫
        ordinalGroupoidInterpolation n =
      ordinalGroupoidInterpolation m ≫ ordinalGroupoidNerve.map θ := by
  ext d x
  refine CategoryTheory.Functor.ext (fun k ↦ ?_)
  change Codiscrete.mk (if WalkingIso.equivBool (x.2.obj k) then _ else _) =
    Codiscrete.mk (ULift.up (θ.toOrderHom (if WalkingIso.equivBool (x.2.obj k) then
      (x.1.2.obj k).as else (x.1.1.obj k).as).down))
  split <;> rfl

-- A nonconstant time edge traces the reverse edge in the ordinal groupoid.
example :
    let a := Codiscrete.functor fun _ : Fin 2 ↦ ULift.up.{0} (1 : Fin 2)
    let b := Codiscrete.functor fun _ : Fin 2 ↦ ULift.up.{0} (0 : Fin 2)
    let edge := (ordinalGroupoidInterpolation.{0} ⦋1⦌).app (op ⦋1⦌)
      ((a, b), SSet.coherentIso.hom.edge)
    (edge.obj 0).as.down = 1 ∧ (edge.obj 1).as.down = 0 := by
  exact ⟨rfl, rfl⟩

private abbrev nerveColumns (A : SSet.{u}) :=
  horizontalColumnFunctors.flip.obj (coherentNerve.obj A)

private abbrev powerColumns (A : SSet.{u}) :=
  (ordinalGroupoidNerve.op ⋙ internalHom).flip.obj A

private def columnComparison (A : SSet.{u}) : nerveColumns A ≅ powerColumns A :=
  ((flipFunctor _ _ _).mapIso coherentNerveHorizontalColumnsIso).app A

variable {A B : SSet.{u}} (F : coherentNerve.obj A ⟶ coherentNerve.obj B)

private def columnMap : powerColumns A ⟶ powerColumns B :=
  (columnComparison A).inv ≫ horizontalColumnFunctors.flip.map F ≫ (columnComparison B).hom

private abbrev weight (n : SimplexCategory) := ordinalGroupoidNerve.{u}.obj n

-- In column n, F acts on maps J[n] ⊗ K ⟶ A for any parameter K.
private def columnAction (n : SimplexCategory) {K : SSet.{u}} (f : weight n ⊗ K ⟶ A) :
    weight n ⊗ K ⟶ B :=
  uncurry (curry f ≫ (columnMap F).app (op n))

set_option backward.isDefEq.respectTransparency false in
private theorem columnAction_natural {m n : SimplexCategory} {K L : SSet.{u}}
    (θ : m ⟶ n) (k : L ⟶ K) (f : weight n ⊗ K ⟶ A) :
    (ordinalGroupoidNerve.map θ ⊗ₘ k) ≫ columnAction F n f =
      columnAction F m ((ordinalGroupoidNerve.map θ ⊗ₘ k) ≫ f) := by
  have h : (columnMap F).app (op n) ≫ (pre (ordinalGroupoidNerve.map θ)).app B =
      (pre (ordinalGroupoidNerve.map θ)).app A ≫ (columnMap F).app (op m) :=
    ((columnMap F).naturality θ.op).symm
  simp only [columnAction, tensorHom_def, Category.assoc]
  rw [← uncurry_natural_left, ← uncurry_pre_app, ← curry_pre_app, curry_natural_left]
  simp only [Category.assoc, h]

-- A constant family is pulled back along the unique ordinal map to [0].
private theorem columnAction_const (s : A ⟶ B)
    (hs : rowZero.map F = rowZero.map (coherentNerve.map s))
    (n : SimplexCategory) {K : SSet.{u}} (y : K ⟶ A) :
    columnAction F n (snd _ _ ≫ y) = snd _ _ ≫ y ≫ s := by
  have h₀ : (columnMap F).app (op ⦋0⦌) = (ihom (weight ⦋0⦌)).map s := by
    let c := coherentNerveHorizontalColumnIso.{u} 0
    change c.inv.app A ≫ rowZero.map F ≫ c.hom.app B = _
    rw [hs]
    change c.inv.app A ≫ (coherentNerve ⋙ horizontalColumnFunctor 0).map s ≫ c.hom.app B = _
    rw [c.hom.naturality, c.inv_hom_id_app_assoc]
  have h := columnAction_natural F (SimplexCategory.isTerminalZero.from n) (𝟙 K)
    (snd _ _ ≫ y)
  unfold columnAction at h
  rw [h₀, ← curry_natural_right, uncurry_curry] at h
  simpa only [columnAction, Category.assoc, CartesianMonoidalCategory.tensorHom_snd_assoc,
    Category.id_comp] using h.symm

-- To apply the column map to an interpolated family, keep u as a parameter,
-- vary v, and replace the original input by the interpolation (u,v,e).
private def columnInput (n : SimplexCategory) {K : SSet.{u}} (e : K ⟶ SSet.coherentIso) :
    weight n ⊗ weight n ⊗ K ⟶ weight n ⊗ K :=
  let v := fst (weight n) (weight n ⊗ K)
  let p := snd (weight n) (weight n ⊗ K)
  let u := p ≫ fst (weight n) K
  let k := p ≫ snd (weight n) K
  lift (lift (lift u v) (k ≫ e) ≫ ordinalGroupoidInterpolation n) k

private theorem columnInput_natural {m n : SimplexCategory} {K L : SSet.{u}}
    (θ : m ⟶ n) (k : L ⟶ K) (e : K ⟶ SSet.coherentIso) :
    (ordinalGroupoidNerve.map θ ⊗ₘ (ordinalGroupoidNerve.map θ ⊗ₘ k)) ≫ columnInput n e =
      columnInput m (k ≫ e) ≫ (ordinalGroupoidNerve.map θ ⊗ₘ k) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [columnInput, Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst_assoc,
      ← ordinalGroupoidInterpolation_natural]
    simp only [← Category.assoc]
    apply congrArg (· ≫ ordinalGroupoidInterpolation n)
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp
  · simp [columnInput]

private theorem columnInput_source (n : SimplexCategory) (K : SSet.{u}) :
    columnInput n (SSet.const (X := K) SSet.coherentIso.x₀) = snd _ _ := by
  apply CartesianMonoidalCategory.hom_ext
  · let a := lift (snd (weight n) (weight n ⊗ K) ≫ fst _ _) (fst _ _)
    have h := congrArg (a ≫ ·) (ordinalGroupoidInterpolation_source n)
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift] at h
    simpa [columnInput, a] using h
  · simp [columnInput]

private theorem columnInput_target (n : SimplexCategory) (K : SSet.{u}) :
    columnInput n (SSet.const (X := K) SSet.coherentIso.x₁) =
      weight n ◁ snd (weight n) K := by
  apply CartesianMonoidalCategory.hom_ext
  · let a := lift (snd (weight n) (weight n ⊗ K) ≫ fst _ _) (fst _ _)
    have h := congrArg (a ≫ ·) (ordinalGroupoidInterpolation_target n)
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift] at h
    simpa [columnInput, a] using h
  · simp [columnInput]

-- Evaluate the output of the column map on the diagonal v = u.
private def columnFamily (n : SimplexCategory) {K : SSet.{u}} (e : K ⟶ SSet.coherentIso)
    (f : weight n ⊗ K ⟶ A) : weight n ⊗ K ⟶ B :=
  lift (fst _ _) (𝟙 _) ≫ columnAction F n (columnInput n e ≫ f)

private theorem columnFamily_natural {m n : SimplexCategory} {K L : SSet.{u}}
    (θ : m ⟶ n) (k : L ⟶ K) (e : K ⟶ SSet.coherentIso) (f : weight n ⊗ K ⟶ A) :
    (ordinalGroupoidNerve.map θ ⊗ₘ k) ≫ columnFamily F n e f =
      columnFamily F m (k ≫ e) ((ordinalGroupoidNerve.map θ ⊗ₘ k) ≫ f) := by
  let j := ordinalGroupoidNerve.{u}.map θ
  have h : (j ⊗ₘ k) ≫ lift (fst _ _) (𝟙 _) =
      lift (fst _ _) (𝟙 _) ≫ (j ⊗ₘ (j ⊗ₘ k)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  unfold columnFamily
  rw [← Category.assoc, h, Category.assoc, columnAction_natural, ← Category.assoc,
    columnInput_natural, Category.assoc]

private theorem columnFamily_source (s : A ⟶ B)
    (hs : rowZero.map F = rowZero.map (coherentNerve.map s))
    (n : SimplexCategory) {K : SSet.{u}} (f : weight n ⊗ K ⟶ A) :
    columnFamily F n (SSet.const SSet.coherentIso.x₀) f = f ≫ s := by
  rw [columnFamily, columnInput_source, columnAction_const F s hs]
  simp

private theorem columnFamily_target (n : SimplexCategory) {K : SSet.{u}}
    (f : weight n ⊗ K ⟶ A) :
    columnFamily F n (SSet.const SSet.coherentIso.x₁) f = columnAction F n f := by
  have h := columnAction_natural F (𝟙 n) (snd (weight n) K) f
  rw [ordinalGroupoidNerve.map_id, id_tensorHom] at h
  rw [columnFamily, columnInput_target, ← h, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerLeft]
  simp

-- Taking the universal family yields a map on the whole exponential.
private def powerHomotopy (n : SimplexCategory) :
    SSet.coherentIso ⊗ (ihom (weight n)).obj A ⟶ (ihom (weight n)).obj B :=
  curry (columnFamily F n (fst _ _) (uncurry (snd _ _)))

private theorem powerHomotopy_apply (n : SimplexCategory) {K : SSet.{u}}
    (e : K ⟶ SSet.coherentIso) (x : K ⟶ (ihom (weight n)).obj A) :
    lift e x ≫ powerHomotopy F n = curry (columnFamily F n e (uncurry x)) := by
  have h := columnFamily_natural F (𝟙 n) (lift e x) (fst _ _) (uncurry (snd _ _))
  rw [ordinalGroupoidNerve.map_id, id_tensorHom, CartesianMonoidalCategory.lift_fst,
    ← uncurry_natural_left, CartesianMonoidalCategory.lift_snd] at h
  rw [powerHomotopy, ← curry_natural_left, h]

-- Naturality of the two inputs of the interpolation makes the column
-- homotopies commute with all vertical operators.
private def columnHomotopy :
    powerColumns A ⋙ tensorLeft SSet.coherentIso ⟶ powerColumns B where
  app n := powerHomotopy F n.unop
  naturality {n m} θ := by
    let j := ordinalGroupoidNerve.{u}.map θ.unop
    let C := (ihom (weight n.unop)).obj A
    have hpair : SSet.coherentIso ◁ (pre j).app A =
        lift (fst SSet.coherentIso C) (snd _ _ ≫ (pre j).app A) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [C, weight]
    have h := columnFamily_natural F θ.unop (𝟙 (SSet.coherentIso ⊗ C))
      (fst _ _) (uncurry (snd _ _))
    rw [tensorHom_id, Category.id_comp, ← uncurry_pre_app] at h
    change SSet.coherentIso ◁ (pre j).app A ≫ powerHomotopy F m.unop =
      powerHomotopy F n.unop ≫ (pre j).app B
    rw [hpair, powerHomotopy_apply, powerHomotopy, curry_pre_app, h]

/-- Insert a vertex of the horizontal parameter into the bisimplicial cylinder. -/
@[expose]
noncomputable def verticallyDiscreteCylinderEndpoint (X : SimplicialObject SSet.{u})
    {K : SSet.{u}} (v : K _⦋0⦌) : X ⟶ verticallyDiscrete.obj K ⊗ X :=
  lift (vertexObjectIsTerminal.from X ≫ verticallyDiscrete.map (SSet.const v)) (𝟙 X)

/-- A coherent homotopy ending at F, constructed by interpolating the two
copies of the ordinal-groupoid weight in each column. -/
def coherentNerveHomotopy :
    verticallyDiscrete.obj SSet.coherentIso ⊗ coherentNerve.obj A ⟶ coherentNerve.obj B :=
  horizontalColumnFunctors.flip.map
    (Functor.whiskerRight (columnComparison A).hom (tensorLeft SSet.coherentIso) ≫
      columnHomotopy F ≫ (columnComparison B).inv)

private theorem endpoint_column (X : SimplicialObject SSet.{u}) {K : SSet.{u}}
    (v : K _⦋0⦌) (n : SimplexCategory) :
    (horizontalColumnFunctors.flip.map (verticallyDiscreteCylinderEndpoint X v)).app (op n) =
      lift (SSet.const v) (𝟙 ((horizontalColumnFunctors.flip.obj X).obj (op n))) := by
  ext m x
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem endpoint_homotopy_column (v : SSet.coherentIso.{u} _⦋0⦌) (n : SimplexCategory) :
    (horizontalColumnFunctors.flip.map
      (verticallyDiscreteCylinderEndpoint (coherentNerve.obj A) v ≫ coherentNerveHomotopy F)).app (op n) =
      curry (columnFamily F n (SSet.const v)
        (uncurry ((columnComparison A).hom.app (op n)))) ≫ (columnComparison B).inv.app (op n) := by
  rw [horizontalColumnFunctors.flip.map_comp, NatTrans.comp_app, endpoint_column]
  change lift (SSet.const v) (𝟙 _) ≫
    SSet.coherentIso ◁ (columnComparison A).hom.app (op n) ≫
    powerHomotopy F n ≫ (columnComparison B).inv.app (op n) = _
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp,
    ← Category.assoc, powerHomotopy_apply]

private theorem columns_ext {X Y : SimplicialObject SSet.{u}} {f g : X ⟶ Y}
    (h : ∀ n : SimplexCategory, (horizontalColumnFunctors.flip.map f).app (op n) =
      (horizontalColumnFunctors.flip.map g).app (op n)) : f = g := by
  ext m n x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h n.unop) m) x

set_option backward.isDefEq.respectTransparency false in
/-- If F agrees with the nerve of s on row zero, the source of its
coherent homotopy is the nerve of s in every bidegree. -/
theorem coherentNerveHomotopy_source (s : A ⟶ B)
    (hs : rowZero.map F = rowZero.map (coherentNerve.map s)) :
    verticallyDiscreteCylinderEndpoint (coherentNerve.obj A) SSet.coherentIso.x₀ ≫
      coherentNerveHomotopy F = coherentNerve.map s := by
  apply columns_ext
  intro n
  rw [endpoint_homotopy_column, columnFamily_source F s hs, curry_natural_right, curry_uncurry]
  let c := coherentNerveHorizontalColumnIso.{u} n.len
  change (c.hom.app A ≫ (ihom (weight n)).map s) ≫ c.inv.app B =
    (coherentNerve ⋙ horizontalColumnFunctor n.len).map s
  rw [← c.hom.naturality, Category.assoc, c.hom_inv_id_app, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The other endpoint recovers the original map of coherent nerves. -/
theorem coherentNerveHomotopy_target :
    verticallyDiscreteCylinderEndpoint (coherentNerve.obj A) SSet.coherentIso.x₁ ≫
      coherentNerveHomotopy F = F := by
  apply columns_ext
  intro n
  rw [endpoint_homotopy_column, columnFamily_target, columnAction, curry_uncurry, curry_uncurry]
  simp [columnMap]

/-- Every map of coherent nerves has a canonical source for this homotopy,
obtained by transporting its zero row across the recovery isomorphisms. -/
theorem coherentNerveHomotopy_source_rowZero :
    verticallyDiscreteCylinderEndpoint (coherentNerve.obj A) SSet.coherentIso.x₀ ≫
      coherentNerveHomotopy F = coherentNerve.map
        (coherentNerveCompRowZeroIso.inv.app A ≫ rowZero.map F ≫ coherentNerveCompRowZeroIso.hom.app B) := by
  apply coherentNerveHomotopy_source
  let e := coherentNerveCompRowZeroIso.{u}
  let s : A ⟶ B := e.inv.app A ≫ rowZero.map F ≫ e.hom.app B
  apply (cancel_mono (e.hom.app B)).1
  change rowZero.map F ≫ e.hom.app B = (coherentNerve ⋙ rowZero).map s ≫ e.hom.app B
  rw [e.hom.naturality s]
  change rowZero.map F ≫ e.hom.app B = e.hom.app A ≫ e.inv.app A ≫ rowZero.map F ≫ e.hom.app B
  rw [e.hom_inv_id_app_assoc]

end LeanFormalizations.CompleteSegalSpaces
