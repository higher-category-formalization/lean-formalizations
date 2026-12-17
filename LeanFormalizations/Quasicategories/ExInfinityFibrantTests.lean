module

import LeanFormalizations.Quasicategories.ExInfinityFibrant

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev innerHorn : SSet.{1} := Λ[2, 1]
private abbrev includeHorn : innerHorn ⟶ (Δ[2] : SSet.{1}) := Λ[2, 1].ι

private theorem noInitialFiller : ¬ ∃ g : Δ[2] ⟶ innerHorn, includeHorn ≫ g = 𝟙 innerHorn := by
  rintro ⟨g, hg⟩
  let φ := g ≫ includeHorn
  have hφ : includeHorn ≫ φ = includeHorn := by
    rw [← Category.assoc, hg, Category.id_comp]
  have fixed (j : Fin 3) : φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      stdSimplex.obj₀Equiv.symm j := by
    have hm : stdSimplex.obj₀Equiv.symm j ∈ (Λ[2, (1 : Fin 3)]).obj (op ⦋0⦌) := by
      rw [horn_obj_zero]
      exact Set.mem_univ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op ⦋0⦌)) ⟨_, hm⟩
  have hId : φ = 𝟙 _ := by
    apply yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    have hj := fixed j
    rw [← yonedaEquiv.symm_apply_apply φ, yonedaEquiv_symm_app] at hj
    exact congrArg (fun z : (Δ[2] : SSet.{1}) _⦋0⦌ => z 0) hj
  have hm := (yonedaEquiv g).property
  rw [SSet.Subcomplex.yonedaEquiv_coe, show g ≫ includeHorn = φ from rfl, hId] at hm
  exact objEquiv_symm_notMem_horn_of_isIso 1 (𝟙 ⦋2⦌) hm

-- The identity horn requires a filler after passing to later stages.
example : ∃ g : Δ[2] ⟶ (exIterate 2).obj innerHorn,
    includeHorn ≫ g = exUnit.app innerHorn ≫ exUnit.app (SSet.ex.obj innerHorn) :=
  exists_exHornExtension 1 (exUnit.app innerHorn)

-- At a positive stage use a horn whose adjunct is the identity on its actual subdivision.
example : ∃ g : (Δ[2] : SSet.{1}) ⟶ SSet.ex.obj (SSet.ex.obj (SSet.sd.obj innerHorn)),
    includeHorn ≫ g =
      SSet.sdExAdjunction.homEquiv innerHorn (SSet.sd.obj innerHorn) (𝟙 _) ≫
        exUnit.app (SSet.ex.obj (SSet.sd.obj innerHorn)) :=
  exists_exHornExtension 1 _

example : ¬ innerHorn.KanComplex ∧ (exInfinity.obj innerHorn).KanComplex := by
  refine ⟨?_, kanComplex_exInfinity innerHorn⟩
  intro h
  obtain ⟨g, hg⟩ := @KanComplex.hornFilling innerHorn h 1 1 (𝟙 innerHorn)
  exact noInitialFiller ⟨g, hg.symm⟩
