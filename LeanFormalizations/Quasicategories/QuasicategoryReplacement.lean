module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences

/-!
# Functorial quasicategory replacement

The inner horn small-object argument factors the maps to the terminal simplicial
set. Its middle objects form a functor with quasicategory values, and the first
maps are inner anodyne. Two-out-of-three then gives the reduction of the
categorical-equivalence test to maps between these replacements.
See [Florian Adler's Joyal equivalence argument](https://github.com/FlorianAdler/inftyCats/blob/c9fe2f3b11f554c1ea2757be1bf64e3a21526a0e/Sections/inftyCats1-5.tex#L1170-L1176).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open scoped Simplicial

universe u

namespace SSet

/-- Small-object factorization using only the inner horn inclusions. -/
instance hasFunctorialFactorization_innerAnodyne_innerFibration :
    HasFunctorialFactorization innerAnodyneExtensions.{u} innerFibrations.{u} := by
  change HasFunctorialFactorization innerHornInclusions.{u}.rlp.llp innerHornInclusions.{u}.rlp
  infer_instance

private noncomputable def innerFactorization :
    FunctorialFactorizationData innerAnodyneExtensions.{u} innerFibrations.{u} :=
  functorialFactorizationData _ _

private noncomputable def terminalArrows : SSet.{u} ⥤ Arrow SSet.{u} where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _) (terminal.hom_ext _ _)
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> simp

/-- Replace a simplicial set by the middle object of its inner horn factorization to a point. -/
noncomputable def quasicategoryReplacement : SSet.{u} ⥤ SSet.{u} :=
  terminalArrows ⋙ innerFactorization.Z

/-- The natural map into the chosen quasicategory replacement. -/
noncomputable def quasicategoryReplacementUnit :
    𝟭 SSet.{u} ⟶ quasicategoryReplacement.{u} where
  app X := innerFactorization.i.app (terminalArrows.obj X)
  naturality _ _ f := innerFactorization.i.naturality (terminalArrows.map f)

/-- The chosen replacement of every simplicial set is a quasicategory. -/
instance quasicategoryReplacement_quasicategory (X : SSet.{u}) :
    Quasicategory (quasicategoryReplacement.obj X) := by
  apply quasicategory_of_hasLiftingProperty _ terminalIsTerminal
  intro n i h₀ hₙ
  have h := innerFactorization.hp (terminalArrows.obj X)
  change innerHornInclusions.rlp (innerFactorization.p.app (terminalArrows.obj X)) at h
  have eq : innerFactorization.p.app (terminalArrows.obj X) =
      terminal.from (quasicategoryReplacement.obj X) := terminal.hom_ext _ _
  rw [eq] at h
  exact h _ (horn_ι_mem_innerHornInclusions h₀ hₙ)

/-- The unit of quasicategory replacement is inner anodyne for every simplicial set. -/
theorem innerAnodyneExtensions_quasicategoryReplacementUnit (X : SSet.{u}) :
    innerAnodyneExtensions (quasicategoryReplacementUnit.app X) :=
  innerFactorization.hi (terminalArrows.obj X)

/-- A map passes the categorical-equivalence test exactly when its functorial replacement does. -/
theorem categoricalEquivalences_quasicategoryReplacement_map_iff
    {X Y : SSet.{u}} (f : X ⟶ Y) :
    categoricalEquivalences (quasicategoryReplacement.map f) ↔ categoricalEquivalences f := by
  have hX := (innerAnodyneExtensions_quasicategoryReplacementUnit X).categoricalEquivalence
  have hY := (innerAnodyneExtensions_quasicategoryReplacementUnit Y).categoricalEquivalence
  have naturality : f ≫ quasicategoryReplacementUnit.app Y =
      quasicategoryReplacementUnit.app X ≫ quasicategoryReplacement.map f :=
    quasicategoryReplacementUnit.naturality f
  constructor
  · intro hf
    apply categoricalEquivalences.of_postcomp f _ hY
    rw [naturality]
    exact categoricalEquivalences.comp_mem _ _ hX hf
  · intro hf
    apply categoricalEquivalences.of_precomp (quasicategoryReplacementUnit.app X) _ hX
    rw [← naturality]
    exact categoricalEquivalences.comp_mem _ _ hf hY

example : categoricalEquivalences (quasicategoryReplacement.map (horn.{u} 2 1).ι) :=
  (categoricalEquivalences_quasicategoryReplacement_map_iff _).2
    ((innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).categoricalEquivalence)

end SSet
