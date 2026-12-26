module

public import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint
public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

/-!
# Lifting the initial prism over a right fibration

A lift on the boundary cylinder restricts to the initial vertex fiber at
its lower endpoint. Lifting a boundary in that fiber fills the lower face
and gives a map on the actual initial prism used in HTT Lemma 2.1.3.4.

[HTT source, Lemma 2.1.3.4](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex)

The same gluing is used for the prescribed data on the initial prism in
[HTT Lemma 2.4.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=154),
April 2017, printed p. 136.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private abbrev lowerEndpoint : (Δ[1] : SSet.{u}).Subcomplex := stdSimplex.face {0}

private theorem lowerEndpoint_ι : lowerEndpoint.{u}.ι = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  change z.val i = 0
  exact Finset.mem_singleton.mp (((stdSimplex.mem_face_iff _ _).mp z.property) i)

private theorem whiskerLeft_lowerEndpoint (A : SSet.{u}) :
    A ◁ lowerEndpoint.{u}.ι = fst A _ ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₀]
  · simp [lowerEndpoint_ι, SSet.ι₀, SSet.comp_const]

/-- The union of the boundary cylinder and the lower endpoint of a standard cylinder. -/
@[expose]
def standardCylinderInitialPrism (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  (boundary n).unionProd (stdSimplex.face {0})

/-- A bottom diagram and a cylinder on the boundary determine a unique map on the
initial prism when they agree on the lower endpoint of the boundary cylinder. -/
theorem existsUnique_standardCylinderInitialPrism_desc {X : SSet.{u}} (n : ℕ)
    (g : (Δ[n] : SSet.{u}) ⟶ X) (h : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (w : SSet.ι₀ ≫ h = (boundary n).ι ≫ g) :
    ∃! H : (standardCylinderInitialPrism n : SSet.{u}) ⟶ X,
      Subcomplex.unionProd.ι₁ (boundary n) (stdSimplex.face {0}) ≫ H = fst _ _ ≫ g ∧
      Subcomplex.unionProd.ι₂ (boundary n) (stdSimplex.face {0}) ≫ H = h := by
  let sq := Subcomplex.unionProd.pushoutObjObj (boundary.{u} n) lowerEndpoint
  have compat : (boundary n).ι ▷ (lowerEndpoint : SSet) ≫ fst _ _ ≫ g =
      (∂Δ[n] : SSet.{u}) ◁ lowerEndpoint.ι ≫ h := by
    rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
    simp only [whiskerLeft_lowerEndpoint, Category.assoc, w]
  refine ⟨sq.isPushout.desc (fst _ _ ≫ g) h compat,
    ⟨sq.isPushout.inl_desc _ _ _, sq.isPushout.inr_desc _ _ _⟩, ?_⟩
  intro H hH
  apply sq.isPushout.hom_ext
  · exact hH.1.trans (sq.isPushout.inl_desc _ _ _).symm
  · exact hH.2.trans (sq.isPushout.inr_desc _ _ _).symm

/-- The prescribed upper boundary extends across the initial prism if the
initial vertex fiber has right lifting against all monomorphisms. -/
theorem exists_initialPrismLift_of_rightFibrations {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (n : ℕ) (g : Δ[n] ⟶ Y)
    (a : (∂Δ[n] : SSet.{u}) ⟶ X) (w : a ≫ p = (boundary n).ι ≫ g)
    (hv : (monomorphisms SSet.{u}).rlp (terminal.from (pullback p
      ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1))) : Δ[0] ⟶ Δ[n]) ≫ g)))) :
    ∃ l : (standardCylinderInitialPrism n : SSet.{u}) ⟶ X,
      SSet.ι₁ ≫ Subcomplex.unionProd.ι₂ (boundary n) (stdSimplex.face {0}) ≫ l = a ∧
      l ≫ p = (standardCylinderInitialPrism n).ι ≫ standardSimplexCylinderCollapse n ≫ g := by
  let i := (boundary.{u} n).ι
  let sq := Subcomplex.unionProd.pushoutObjObj (boundary.{u} n) lowerEndpoint
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let K := pullback p (v ≫ g)
  obtain ⟨l, hl, hbase, h, hlow, _⟩ := exists_boundaryCylinderLift_of_rightFibrations p hp n g a w
  let fiberSquare : CommSq h i (terminal.from K) (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨fill⟩ := ((hv i (show Mono i from inferInstance)).sq_hasLift fiberSquare).exists_lift
  let lower := fill.l ≫ pullback.fst p (v ≫ g)
  have compat : SSet.ι₀ ≫ l = i ≫ lower := by
    dsimp only [lower]
    rw [← Category.assoc, fill.fac_left, hlow]
  obtain ⟨lift, ⟨hBottom, hBoundary⟩, _⟩ :=
    existsUnique_standardCylinderInitialPrism_desc n lower l compat
  change sq.inl ≫ lift = fst _ _ ≫ lower at hBottom
  change sq.inr ≫ lift = l at hBoundary
  refine ⟨lift, ?_, ?_⟩
  · change SSet.ι₁ ≫ sq.inr ≫ lift = a
    rw [hBoundary]
    exact hl
  · change lift ≫ p = sq.ι ≫ standardSimplexCylinderCollapse n ≫ g
    apply sq.isPushout.hom_ext
    · calc
        sq.inl ≫ lift ≫ p = (fst _ _ ≫ lower) ≫ p :=
          (Category.assoc sq.inl lift p).symm.trans (congrArg (· ≫ p) hBottom)
        _ = _ := by
          rw [← Category.assoc sq.inl, sq.inl_ι]
          change (fst (Δ[n] : SSet.{u}) (lowerEndpoint : SSet) ≫ lower) ≫ p =
            (Δ[n] : SSet.{u}) ◁ lowerEndpoint.ι ≫ standardSimplexCylinderCollapse n ≫ g
          simp only [lower, Category.assoc]
          rw [pullback.condition, whiskerLeft_lowerEndpoint, Category.assoc,
            ← Category.assoc SSet.ι₀, (standardSimplexCylinderCollapse_endpoints n).1]
          simp only [v, ← Category.assoc, SSet.comp_const]
    · calc
        sq.inr ≫ lift ≫ p = l ≫ p :=
          (Category.assoc sq.inr lift p).symm.trans (congrArg (· ≫ p) hBoundary)
        _ = _ := by
          rw [← Category.assoc sq.inr, sq.inr_ι]
          exact hbase

/-- Nonempty vertex fibers give lifting against the boundary of a point. -/
theorem hasLiftingProperty_boundaryZero_of_nonempty_fibers {X Y : SSet.{u}} (p : X ⟶ Y)
    (h : ∀ g : (Δ[0] : SSet.{u}) ⟶ Y, Nonempty ((pullback p g) _⦋0⦌)) :
    HasLiftingProperty (boundary 0).ι p := by
  refine ⟨fun {a g} _ ↦ ?_⟩
  obtain ⟨x⟩ := h g
  let l := yonedaEquiv.symm x
  have hb : IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  refine CommSq.HasLift.mk' ⟨l ≫ pullback.fst p g, hb.hom_ext _ _, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (l ≫ pullback.snd p g) (𝟙 _), Category.id_comp]

end LeanFormalizations.Quasicategories
