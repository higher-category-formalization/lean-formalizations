module

public import LeanFormalizations.Quasicategories.SubdivisionLastVertex
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# The sequential extension functor

The last-vertex map on standard simplex subdivisions extends along the left Kan extension
defining subdivision. Its mate under the subdivision-extension adjunction gives the transition
from each iterate to the next. The colimit is Kan's extension functor `Ex∞`, as in
[Kerodon, Construction 3.3.6.1](https://kerodon.net/tag/00ZA).

Finite limits commute with the colimit because the sequence is filtered and simplicial-set
limits and colimits are computed degreewise.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

/-- The natural last-vertex map on arbitrary simplicial sets. -/
def sdLastVertex : SSet.sd.{u} ⟶ 𝟭 (SSet.{u}) :=
  SSet.sd.descOfIsLeftKanExtension SSet.stdSimplex.sdIso.inv _
    (subdivisionLastVertex ≫ SSet.stdSimplex.rightUnitor.inv)

@[reassoc (attr := simp)]
theorem sdLastVertex_stdSimplex (n : SimplexCategory) :
    SSet.stdSimplex.sdIso.inv.app n ≫ sdLastVertex.{u}.app (SSet.stdSimplex.obj n) =
      subdivisionLastVertex.app n := by
  simp [sdLastVertex]

/-- The mate of the last-vertex map under the subdivision-extension adjunction. -/
def exUnit : 𝟭 (SSet.{u}) ⟶ SSet.ex.{u} where
  app X := SSet.sdExAdjunction.homEquiv X X (sdLastVertex.app X)
  naturality X Y f := by
    change f ≫ SSet.sdExAdjunction.homEquiv Y Y (sdLastVertex.app Y) =
      SSet.sdExAdjunction.homEquiv X X (sdLastVertex.app X) ≫ SSet.ex.map f
    rw [← SSet.sdExAdjunction.homEquiv_naturality_left,
      ← SSet.sdExAdjunction.homEquiv_naturality_right]
    exact congrArg (SSet.sdExAdjunction.homEquiv X Y) (sdLastVertex.naturality f)

@[simp]
theorem exUnit_adjoint (X : SSet.{u}) :
    (SSet.sdExAdjunction.homEquiv X X).symm (exUnit.app X) = sdLastVertex.app X :=
  Equiv.symm_apply_apply _ _

/-- Under the subdivision adjunction, postcomposing a simplex with the unit
corresponds to precomposing it with its standard last-vertex map. -/
theorem exUnit_adjoint_stdSimplex {n : SimplexCategory} {X : SSet.{u}}
    (f : SSet.stdSimplex.obj n ⟶ X) :
    (SSet.sdExAdjunction.homEquiv _ X).symm (f ≫ exUnit.app X) =
      SSet.stdSimplex.sdIso.hom.app n ≫ subdivisionLastVertex.app n ≫ f := by
  rw [SSet.sdExAdjunction.homEquiv_naturality_left_symm, exUnit_adjoint]
  rw [sdLastVertex.naturality]
  simp only [← sdLastVertex_stdSimplex.{u} n, Category.assoc, Iso.hom_inv_id_app_assoc, Functor.id_map]

/-- The `n`th iterate of the extension functor. -/
def exIterate : ℕ → SSet.{u} ⥤ SSet.{u}
  | 0 => 𝟭 _
  | n + 1 => exIterate n ⋙ SSet.ex

/-- The extension sequence, whose `n`th transition is the mate evaluated on `Ex^n(X)`. -/
def exSequence : ℕ ⥤ (SSet.{u} ⥤ SSet.{u}) :=
  Functor.ofSequence (X := exIterate.{u}) fun n =>
    (exIterate n).rightUnitor.inv ≫ whiskerLeft (exIterate n) exUnit

@[simp]
theorem exSequence_map_succ_app (n : ℕ) (X : SSet.{u}) :
    (exSequence.map (homOfLE (Nat.le_succ n))).app X =
      exUnit.app ((exIterate n).obj X) := by
  simp only [exSequence, Functor.ofSequence_map_homOfLE_succ]
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

/-- Kan's sequential extension of a simplicial set. -/
def exInfinity : SSet.{u} ⥤ SSet.{u} :=
  colimit exSequence.{u}

/-- The inclusion of the `n`th stage of the extension sequence. -/
def exInfinityι (n : ℕ) : exIterate.{u} n ⟶ exInfinity :=
  colimit.ι exSequence.{u} n

@[reassoc (attr := simp)]
theorem exInfinityι_succ (n : ℕ) (X : SSet.{u}) :
    exUnit.app ((exIterate n).obj X) ≫ (exInfinityι (n + 1)).app X =
      (exInfinityι n).app X := by
  rw [← exSequence_map_succ_app]
  exact congr($(colimit.w exSequence.{u} (homOfLE (Nat.le_succ n))).app X)

/-- The natural comparison from the zeroth stage to `Ex∞`. -/
def exInfinityUnit : 𝟭 (SSet.{u}) ⟶ exInfinity :=
  exInfinityι 0

/-- The colimit cocone for the extension sequence evaluated at `X`. -/
def exInfinityCocone (X : SSet.{u}) :
    Cocone (exSequence.{u} ⋙ (evaluation _ _).obj X) :=
  ((evaluation _ _).obj X).mapCocone (colimit.cocone exSequence.{u})

/-- At each simplicial set the extension sequence has colimit `Ex∞(X)`. -/
def exInfinityIsColimit (X : SSet.{u}) : IsColimit (exInfinityCocone X) :=
  isColimitOfPreserves ((evaluation _ _).obj X) (colimit.isColimit exSequence.{u})

instance (n : ℕ) : PreservesFiniteLimits (exIterate.{u} n) := by
  induction n with
  | zero => exact inferInstanceAs (PreservesFiniteLimits (𝟭 (SSet.{u})))
  | succ n _ =>
    change PreservesFiniteLimits (exIterate.{u} n ⋙ SSet.ex)
    exact inferInstanceAs (PreservesFiniteLimits (exIterate.{u} n ⋙ SSet.ex))

instance : PreservesFiniteLimits exInfinity.{u} := by
  have : PreservesFiniteLimits exSequence.{u}.flip :=
    preservesFiniteLimits_of_evaluation _ fun n =>
      inferInstanceAs (PreservesFiniteLimits (exIterate.{u} n))
  have : PreservesFiniteLimits (colim : (ℕ ⥤ SSet.{u}) ⥤ SSet.{u}) :=
    ⟨fun _ _ _ => inferInstance⟩
  exact preservesFiniteLimits_of_natIso (colimitIsoFlipCompColim exSequence.{u}).symm

end

end LeanFormalizations.Quasicategories
