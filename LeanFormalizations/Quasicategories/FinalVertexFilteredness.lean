module

public import LeanFormalizations.Quasicategories.FilteredDiagrams
public import LeanFormalizations.Quasicategories.FinalObjects

import LeanFormalizations.Quasicategories.RightMappingSpaceFinal

/-!
# Filteredness at a final vertex

Every diagram has a right cone with apex at a specified final vertex.
In a quasicategory this gives filteredness at every regular cardinal
(HTT Remark 5.3.1.17).
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

/-- Every diagram has a right cone with any specified final vertex as its apex. -/
theorem exists_rightCone_of_isFinal {C K : SSet.{u}} (y : C _⦋0⦌)
    (hy : IsFinal C y) (f : K ⟶ C) :
    ∃ g : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl K Δ[0] ≫ g = f ∧ simplicialJoinInr K Δ[0] ≫ g = SSet.const y := by
  let P := (Δ[0] : SSet.{u})
  let p : Under P := Under.mk (SSet.const y)
  let π := leftJoinExtensionsProjection p.hom
  let i := (⊥ : K.Subcomplex).ι
  have hi : Mono i := inferInstanceAs (Mono (⊥ : K.Subcomplex).ι)
  have : HasLiftingProperty i π := rlp_leftJoinExtensionsProjection_of_isFinal y hy i hi
  let h := SSet.Subcomplex.isInitialBot (X := K)
  let a := h.to (leftJoinExtensions p.hom)
  have sq : CommSq a i π f := ⟨h.hom_ext _ _⟩
  let e := (simplicialJoinUnderRightAdjunction P).homEquiv K p
  let cone := e.symm sq.lift
  have hcone : e cone = sq.lift := e.apply_symm_apply sq.lift
  have hproj := simplicialJoinUnderRight_homEquiv_projection cone
  change e cone ≫ π = simplicialJoinInl K P ≫ cone.right at hproj
  rw [hcone] at hproj
  exact ⟨cone.right, hproj.symm.trans sq.fac_right, Under.w cone⟩

/-- A quasicategory with a final vertex is `κ`-filtered for every regular `κ`
(HTT Remark 5.3.1.17). -/
theorem isKappaFiltered_of_isFinal {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (y : C _⦋0⦌) (hy : IsFinal C y) :
    IsKappaFiltered C κ := by
  obtain ⟨r, hr, _⟩ := exists_rightCone_of_isFinal y hy (𝟙 C)
  exact isKappaFiltered_of_retract hκ r hr

end LeanFormalizations.Quasicategories
