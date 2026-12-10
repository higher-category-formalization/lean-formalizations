module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveAdjunction

/-!
# The ordinal-groupoid realization and singular adjunction

The left Kan extension of the ordinal-groupoid nerve along simplicial Yoneda
is left adjoint to the simplicial set of maps out of the ordinal-groupoid
weights. This is the vertical construction in the coherent nerve of
Riehl–Verity, *Elements of ∞-Category Theory*, Proposition E.2.2(ii).
-/

@[expose] public section

open CategoryTheory Functor MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- Extend the ordinal-groupoid nerve functor along simplicial Yoneda. -/
noncomputable def ordinalGroupoidRealization : SSet.{u} ⥤ SSet.{u} :=
  uliftYoneda.{u}.leftKanExtension ordinalGroupoidNerve

/-- In degree `n`, take the set of simplicial maps out of `I[n]`. -/
def ordinalGroupoidSingular : SSet.{u} ⥤ SSet.{u} :=
  yoneda ⋙ (whiskeringLeft _ _ _).obj ordinalGroupoidNerve.op

private def ordinalGroupoidSingularComparison :
    Presheaf.restrictedULiftYoneda.{u} ordinalGroupoidNerve.{u} ≅ ordinalGroupoidSingular.{u} :=
  NatIso.ofComponents (fun _ ↦
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.toIso) (fun _ ↦ rfl)) (fun _ ↦ rfl)

/-- The vertical realization is left adjoint to maps out of the ordinal-groupoid weights. -/
@[no_expose]
noncomputable def ordinalGroupoidAdjunction :
    ordinalGroupoidRealization.{u} ⊣ ordinalGroupoidSingular.{u} :=
  (Presheaf.uliftYonedaAdjunction.{u} _
    (uliftYoneda.{u}.leftKanExtensionUnit ordinalGroupoidNerve.{u})).ofNatIsoRight
      ordinalGroupoidSingularComparison

/-- The vertical realization recovers the original weights on representables, naturally in
the simplex index. -/
@[no_expose]
noncomputable def ordinalGroupoidRealizationStdSimplexIso :
    SSet.stdSimplex.{u} ⋙ ordinalGroupoidRealization ≅ ordinalGroupoidNerve :=
  Presheaf.isExtensionAlongULiftYoneda.{u} ordinalGroupoidNerve

/-- The coherent nerve applies the vertical singular functor to the horizontal exponentials. -/
theorem coherentNerve_eq_ordinalGroupoidSingular :
    coherentNerve.{u} = (SSet.stdSimplex.op ⋙ internalHom ⋙
      (whiskeringRight _ _ _).obj ordinalGroupoidSingular).flip :=
  rfl

-- Both vertices of the walking isomorphism restrict its identity by the actual coface map.
example (i : Fin 2) :
    (ordinalGroupoidSingular.{0}.obj (ordinalGroupoidNerve.obj ⦋1⦌)).map
        (SimplexCategory.δ i).op (𝟙 _) =
      ordinalGroupoidNerve.map (SimplexCategory.δ i) := by
  change ordinalGroupoidNerve.map (SimplexCategory.δ i) ≫ 𝟙 _ = _
  exact Category.comp_id _

end LeanFormalizations.CompleteSegalSpaces
