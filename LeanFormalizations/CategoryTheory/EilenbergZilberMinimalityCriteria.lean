module

public import LeanFormalizations.CategoryTheory.EilenbergZilberMinimalModels
public import LeanFormalizations.CategoryTheory.EilenbergZilberMinimalModelRetractions
public import LeanFormalizations.CategoryTheory.EilenbergZilberMinimalWeakEquivalences
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# Equivalent criteria for minimal complexes

Cisinski, *Higher Categories and Homotopical Algebra*, Theorem 5.1.11.
The rigidity of a fibrant presheaf is equivalent to each of the four conditions
on maps to or from that presheaf.
-/

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra
open LeanFormalizations.PresheafCylinder

universe u v w

namespace LeanFormalizations.EilenbergZilber

variable {A : Type u} [Category.{v} A] [ModelCategory (Aᵒᵖ ⥤ Type (max w v))]
variable (E : EilenbergZilber A) (I : RelativeCylinderData (Aᵒᵖ ⥤ Type (max w v)))

/-- A fibrant presheaf in which sections homotopic relative to their
representable boundary are equal. -/
@[expose] public def IsMinimalComplex (X : Aᵒᵖ ⥤ Type (max w v)) : Prop :=
  IsFibrant X ∧ ∀ (a : A) (x y : uliftYoneda.{w}.obj a ⟶ X),
    I.BoundaryHomotopic (E.boundary a).uliftFunctorInclusion x y → x = y

private theorem isMinimalComplex_of_mono {S X : Aᵒᵖ ⥤ Type (max w v)} [IsFibrant S]
    (i : S ⟶ X) [Mono i] (hX : E.IsMinimalComplex I X) : E.IsMinimalComplex I S := by
  refine ⟨inferInstance, fun a x y h => (cancel_mono i).mp (hX.2 a _ _ ?_)⟩
  obtain ⟨hxy, H, h₀, h₁, hboundary⟩ := h
  refine ⟨?_, H ≫ i, ?_, ?_, ?_⟩
  · simpa only [Category.assoc] using hxy =≫ i
  · rw [← Category.assoc, h₀]
  · rw [← Category.assoc, h₁]
  · simpa only [Category.assoc] using hboundary =≫ i

/-- Cisinski 5.1.11. The five criteria for minimality of a fibrant presheaf,
in their source order. All the maps are maps of the given presheaves. -/
public theorem minimality_tfae
    [PreservesColimitsOfSize.{max u v w, max u v w} I.cylinder]
    (cof_mono : ∀ {U V : Aᵒᵖ ⥤ Type (max w v)} (f : U ⟶ V), Cofibration f ↔ Mono f)
    (X : Aᵒᵖ ⥤ Type (max w v)) [IsFibrant X] :
    List.TFAE
      [E.IsMinimalComplex I X,
       ∀ (S : Aᵒᵖ ⥤ Type (max w v)) (p : X ⟶ S), trivialFibrations _ p → IsIso p,
       ∀ (S : Aᵒᵖ ⥤ Type (max w v)) (i : S ⟶ X),
         IsFibrant S → trivialCofibrations _ i → IsIso i,
       ∀ (S : Aᵒᵖ ⥤ Type (max w v)) (p : X ⟶ S),
         E.IsMinimalComplex I S → WeakEquivalence p → IsIso p,
       ∀ (S : Aᵒᵖ ⥤ Type (max w v)) (i : S ⟶ X),
         E.IsMinimalComplex I S → WeakEquivalence i → IsIso i] := by
  have mono_cof {U V : Aᵒᵖ ⥤ Type (max w v)} {f : U ⟶ V} (hf : Mono f) : Cofibration f :=
    (cof_mono f).mpr hf
  obtain ⟨M, hM, hι, hminimal⟩ := E.exists_minimalModel I (F := X) mono_cof
  let : IsFibrant M.toFunctor := hM
  have hMminimal : E.IsMinimalComplex I M.toFunctor := ⟨hM, hminimal⟩
  obtain ⟨r, _, hr⟩ := E.exists_trivialFibration_retraction_of_minimalModel I cof_mono
    M.ι hι hminimal
  let : WeakEquivalence r := (weakEquivalence_iff _).mpr hr.2
  let : WeakEquivalence M.ι := (weakEquivalence_iff _).mpr hι.2
  tfae_have 1 → 4 := by
    intro hX S p hS hp
    let : IsFibrant S := hS.1
    let : WeakEquivalence p := hp
    exact E.isIso_of_weakEquivalence_between_minimal I mono_cof hX.2 hS.2 p
  tfae_have 4 → 1 := by
    intro h
    let : IsIso r := h _ r hMminimal inferInstance
    exact E.isMinimalComplex_of_mono I r hMminimal
  tfae_have 1 → 5 := by
    intro hX S i hS hi
    let : IsFibrant S := hS.1
    let : WeakEquivalence i := hi
    exact E.isIso_of_weakEquivalence_between_minimal I mono_cof hS.2 hX.2 i
  tfae_have 5 → 1 := by
    intro h
    let : IsIso M.ι := h _ M.ι hMminimal inferInstance
    exact E.isMinimalComplex_of_mono I (inv M.ι) hMminimal
  tfae_have 1 → 3 := by
    intro hX S i hS hi
    let : Mono i := (cof_mono i).mp ((cofibration_iff i).mpr hi.1)
    let : WeakEquivalence i := (weakEquivalence_iff i).mpr hi.2
    have hSminimal := E.isMinimalComplex_of_mono I i hX
    exact E.isIso_of_weakEquivalence_between_minimal I mono_cof hSminimal.2 hX.2 i
  tfae_have 3 → 2 := by
    intro h S p hp
    let : IsCofibrant S := mono_cof (f := initial.to S) inferInstance
    let : HasLiftingProperty (initial.to S) p :=
      MorphismProperty.hasLiftingProperty_of_wfs _ _ (mem_cofibrations _) hp
    let sq : CommSq (initial.to X) (initial.to S) p (𝟙 S) :=
      ⟨initialIsInitial.hom_ext _ _⟩
    let s := sq.lift
    have hs : s ≫ p = 𝟙 S := sq.fac_right
    let : Mono s := mono_of_mono_fac hs
    let : WeakEquivalence p := (weakEquivalence_iff p).mpr hp.2
    let : WeakEquivalence s := weakEquivalence_of_postcomp_of_fac hs
    let : Cofibration s := mono_cof inferInstance
    have retract : RetractArrow (terminal.from S) (terminal.from X) := by
      refine ⟨Arrow.homMk s (𝟙 _) (terminalIsTerminal.hom_ext _ _),
        Arrow.homMk p (𝟙 _) (terminalIsTerminal.hom_ext _ _), ?_⟩
      exact Arrow.hom_ext _ _ hs (Category.comp_id _)
    have hS : IsFibrant S :=
      (fibration_iff _).mpr (MorphismProperty.of_retract retract (mem_fibrations _))
    let : IsIso s := h S s hS (mem_trivialCofibrations _)
    let : IsIso (s ≫ p) := hs ▸ inferInstanceAs (IsIso (𝟙 S))
    exact IsIso.of_isIso_comp_left s p
  tfae_have 2 → 1 := by
    intro h
    let : IsIso r := h _ r hr
    exact E.isMinimalComplex_of_mono I r hMminimal
  tfae_finish

end LeanFormalizations.EilenbergZilber
