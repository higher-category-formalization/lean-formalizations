module

public import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint
public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

/-!
# Lifting the initial prism over a right fibration

A lift on the boundary cylinder restricts to the initial vertex fiber at
its lower endpoint. Lifting a boundary in that fiber fills the lower face
and gives a map on the actual initial prism used in HTT Lemma 2.1.3.4.

[HTT source, Lemma 2.1.3.4](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex)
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
  let j := lowerEndpoint.{u}.ι
  let sq := Subcomplex.unionProd.pushoutObjObj (boundary.{u} n) lowerEndpoint
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let K := pullback p (v ≫ g)
  obtain ⟨l, hl, hbase, h, hlow, _⟩ := exists_boundaryCylinderLift_of_rightFibrations p hp n g a w
  let fiberSquare : CommSq h i (terminal.from K) (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨fill⟩ := ((hv i (show Mono i from inferInstance)).sq_hasLift fiberSquare).exists_lift
  let lower := fst (Δ[n] : SSet.{u}) (lowerEndpoint : SSet) ≫ fill.l ≫ pullback.fst p (v ≫ g)
  have compat : i ▷ (lowerEndpoint : SSet) ≫ lower = (∂Δ[n] : SSet.{u}) ◁ j ≫ l := by
    dsimp only [lower, j]
    rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc,
      ← Category.assoc i fill.l, fill.fac_left, hlow, whiskerLeft_lowerEndpoint, Category.assoc]
  let lift := sq.isPushout.desc lower l compat
  refine ⟨lift, ?_, ?_⟩
  · change SSet.ι₁ ≫ sq.inr ≫ lift = a
    rw [sq.isPushout.inr_desc]
    exact hl
  · change lift ≫ p = sq.ι ≫ standardSimplexCylinderCollapse n ≫ g
    apply sq.isPushout.hom_ext
    · rw [← Category.assoc, sq.isPushout.inl_desc, ← Category.assoc sq.inl, sq.inl_ι]
      change fst (Δ[n] : SSet.{u}) (lowerEndpoint : SSet) ≫ fill.l ≫
          pullback.fst p (v ≫ g) ≫ p =
        (Δ[n] : SSet.{u}) ◁ lowerEndpoint.ι ≫ standardSimplexCylinderCollapse n ≫ g
      rw [pullback.condition, whiskerLeft_lowerEndpoint, Category.assoc,
        ← Category.assoc SSet.ι₀, (standardSimplexCylinderCollapse_endpoints n).1]
      simp only [v, ← Category.assoc, SSet.comp_const]
    · rw [← Category.assoc, sq.isPushout.inr_desc, ← Category.assoc sq.inr, sq.inr_ι]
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
