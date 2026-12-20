module

public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Kan comparison for products

The actual map between two supplied limit fans is a Kan fibration when its
component maps are Kan fibrations. Supplied products of Kan complexes are Kan,
and component simplicial homotopy inverses assemble into an ordinary simplicial
homotopy inverse of the actual product comparison. The index type need not be
nonempty, and all three results use only the indicated limit fans.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe u w

namespace LeanFormalizations.Quasicategories

open SSet

/-- A map between supplied products of simplicial sets is a Kan fibration if
its actual coordinate maps are Kan fibrations. -/
theorem fibration_of_limit_fans {I : Type w} {X Y : I → SSet.{u}}
    {c : Fan X} {d : Fan Y} (hc : IsLimit c) (hd : IsLimit d)
    (f : c.pt ⟶ d.pt) (g : ∀ i, X i ⟶ Y i)
    (comm : ∀ i, f ≫ d.proj i = c.proj i ≫ g i)
    (hg : ∀ i, Fibration (g i)) : Fibration f := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  constructor
  intro a b sq
  let squares (i : I) : CommSq (a ≫ c.proj i) j (g i) (b ≫ d.proj i) :=
    ⟨by rw [Category.assoc, ← comm i, ← Category.assoc, sq.w, Category.assoc]⟩
  have lifts (i : I) : (squares i).HasLift :=
    ((SSet.modelCategoryQuillen.fibration_iff _).1 (hg i) j hj).sq_hasLift (squares i)
  let components (i : I) : B ⟶ X i := by
    letI := lifts i
    exact (squares i).lift
  have left (i : I) : j ≫ components i = a ≫ c.proj i := by
    let := lifts i
    exact (squares i).fac_left
  have right (i : I) : components i ≫ g i = b ≫ d.proj i := by
    let := lifts i
    exact (squares i).fac_right
  refine CommSq.HasLift.mk' ⟨Fan.IsLimit.lift hc components, ?_, ?_⟩
  · apply Fan.IsLimit.hom_ext hc
    intro i
    rw [Category.assoc, Fan.IsLimit.fac, left i]
  · apply Fan.IsLimit.hom_ext hd
    intro i
    rw [Category.assoc, comm i, ← Category.assoc, Fan.IsLimit.fac, right i]

/-- The point of a supplied limit fan of Kan complexes is Kan, including for
an empty index type. -/
theorem kanComplex_of_limit_fan {I : Type w} {X : I → SSet.{u}}
    {c : Fan X} (hc : IsLimit c) (h : ∀ i, (X i).KanComplex) : c.pt.KanComplex := by
  let d : Fan (fun _ : I ↦ (⊤_ SSet.{u})) := Fan.mk _ (fun _ ↦ 𝟙 _)
  let hd : IsLimit d := Fan.IsLimit.mk d (fun s ↦ terminal.from s.pt)
    (fun _ _ ↦ Subsingleton.elim _ _) (fun s m _ ↦
      show m = terminal.from s.pt from terminal.hom_ext _ _)
  apply (isFibrant_iff c.pt).2
  apply fibration_of_limit_fans hc hd (terminal.from c.pt) (fun i ↦ terminal.from (X i))
  · intro i
    exact Subsingleton.elim _ _
  · intro i
    exact (isFibrant_iff (X i)).1 (h i)

/-- Component homotopy inverses induce a homotopy inverse of the actual map
between supplied limit fans, using ordinary simplicial cylinder homotopies. -/
theorem hasSimplicialHomotopyInverse_of_limit_fans {I : Type w} {X Y : I → SSet.{u}}
    {c : Fan X} {d : Fan Y} (hc : IsLimit c) (hd : IsLimit d)
    (f : c.pt ⟶ d.pt) (g : ∀ i, X i ⟶ Y i)
    (comm : ∀ i, f ≫ d.proj i = c.proj i ≫ g i)
    (hg : ∀ i, HasSimplicialHomotopyInverse (g i)) : HasSimplicialHomotopyInverse f := by
  classical
  choose t hX hY using hg
  let H (i : I) := Classical.choice (hX i)
  let K (i : I) := Classical.choice (hY i)
  let s := Fan.IsLimit.lift hc (fun i ↦ d.proj i ≫ t i)
  have hs (i : I) : s ≫ c.proj i = d.proj i ≫ t i := Fan.IsLimit.fac hc _ i
  let hSource := Fan.IsLimit.lift hc (fun i ↦ c.proj i ▷ Δ[1] ≫ (H i).h)
  let hTarget := Fan.IsLimit.lift hd (fun i ↦ d.proj i ▷ Δ[1] ≫ (K i).h)
  have hSourceProj (i : I) : hSource ≫ c.proj i = c.proj i ▷ Δ[1] ≫ (H i).h :=
    Fan.IsLimit.fac hc _ i
  have hTargetProj (i : I) : hTarget ≫ d.proj i = d.proj i ▷ Δ[1] ≫ (K i).h :=
    Fan.IsLimit.fac hd _ i
  refine ⟨s, ⟨simplicialHomotopyOfCylinder hSource ?_ ?_⟩,
    ⟨simplicialHomotopyOfCylinder hTarget ?_ ?_⟩⟩
  · apply Fan.IsLimit.hom_ext hc
    intro i
    rw [Category.assoc, hSourceProj, SSet.ι₀_comp_assoc, (H i).h₀,
      Category.assoc, hs i, ← Category.assoc, ← comm i, Category.assoc]
  · apply Fan.IsLimit.hom_ext hc
    intro i
    rw [Category.assoc, hSourceProj, SSet.ι₁_comp_assoc, (H i).h₁, Category.comp_id, Category.id_comp]
  · apply Fan.IsLimit.hom_ext hd
    intro i
    rw [Category.assoc, hTargetProj, SSet.ι₀_comp_assoc, (K i).h₀,
      Category.assoc s f, comm i, ← Category.assoc s, hs i, Category.assoc]
  · apply Fan.IsLimit.hom_ext hd
    intro i
    rw [Category.assoc, hTargetProj, SSet.ι₁_comp_assoc, (K i).h₁, Category.comp_id, Category.id_comp]

end LeanFormalizations.Quasicategories
