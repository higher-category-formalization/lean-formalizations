module

public import LeanFormalizations.Quasicategories.ExInfinity
public import LeanFormalizations.Quasicategories.SubdivisionPosetNerve
public import LeanFormalizations.Quasicategories.SubdivisionChainHomotopy

import LeanFormalizations.Quasicategories.KanHomotopyCategory
import Mathlib.CategoryTheory.Functor.KanExtension.AdjunctionPreserves

/-!
# Homotopy between the two Ex-unit maps

The subdivision of the last-vertex map and the last-vertex map of the
subdivision agree up to a simplicial homotopy. The inclusion of the chain of
maxima in the largest inner chain gives the homotopy on poset nerves.
The subdivision left Kan extension extends the cylinder from standard simplices
to all simplicial sets. Transposing along the subdivision-extension
adjunction gives the homotopy of the two unit maps in
[Kerodon, Proposition 3.3.5.8](https://kerodon.net/tag/00Z8).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite MonoidalCategory
open PartialOrder SSet CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev Chains := PartOrd.nonemptyFiniteChainsFunctor
private abbrev Nerve := PartOrd.nerveFunctor
private abbrev Ordinal (n : SimplexCategory) := SimplexCategory.toPartOrd.{u}.obj n
private abbrev S := SSet.sd
private abbrev standard := SSet.stdSimplex
private abbrev maxHom (P : PartOrd.{u}) : Chains.obj P ⟶ P :=
  PartOrd.ofHom (finiteChainMaximum (P := P))

private theorem maxHom_naturality {P Q : PartOrd.{u}} (f : P ⟶ Q) :
    Chains.map f ≫ maxHom Q = maxHom P ≫ f := by
  apply PartOrd.hom_ext
  apply OrderHom.ext
  funext s
  exact finiteChainMaximum_map f.hom s

/-- On a poset nerve, the last-vertex map is induced by the maximum of a chain. -/
theorem sdLastVertex_on_nerve (P : PartOrd.{u}) :
    sdLastVertex.app (PartOrd.nerveFunctor.obj P) =
      sdPosetNerveIso.hom.app P ≫
        PartOrd.nerveFunctor.map (PartOrd.ofHom (finiteChainMaximum (P := P))) := by
  let colimit := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
    S SSet.stdSimplex.sdIso.inv (Nerve.obj P)
  apply colimit.hom_ext
  intro σ
  let n := σ.left
  obtain ⟨f, hσ⟩ := exists_orderMap_of_nerveSimplex σ.hom
  let e := SSet.stdSimplex.isoNerve.{u} n.len
  change (SSet.stdSimplex.sdIso.inv.app n ≫ SSet.sd.map σ.hom) ≫ sdLastVertex.app (Nerve.obj P) =
    (SSet.stdSimplex.sdIso.inv.app n ≫ SSet.sd.map σ.hom) ≫
      sdPosetNerveIso.hom.app P ≫ Nerve.map (maxHom P)
  simp only [Category.assoc, sdLastVertex.naturality, Functor.id_map, sdLastVertex_stdSimplex_assoc]
  rw [← hσ, sdPosetNerveIso_hom_simplex_assoc]
  change (Nerve.map (PartOrd.ofHom (subdivisionMaximum n.len)) ≫ e.inv) ≫
      e.hom ≫ Nerve.map f = Nerve.map (Chains.map f) ≫ Nerve.map (maxHom P)
  erw [Category.assoc, e.inv_hom_id_assoc, ← Nerve.map_comp, ← Nerve.map_comp,
    maxHom_naturality]
  congr 2
  exact congrArg PartOrd.ofHom (finiteChainMaximum_eq_subdivisionMaximum n.len).symm

private def sdTwiceNerveIso :
    Nerve.{u} ⋙ S ⋙ S ≅ Chains ⋙ Chains ⋙ Nerve :=
  (Functor.associator Nerve S S).symm ≪≫
    isoWhiskerRight sdPosetNerveIso S ≪≫
    Functor.associator Chains Nerve S ≪≫
    isoWhiskerLeft Chains sdPosetNerveIso

private theorem sdTwiceNerveIso_hom (P : PartOrd.{u}) :
    sdTwiceNerveIso.hom.app P =
      SSet.sd.map (sdPosetNerveIso.hom.app P) ≫ sdPosetNerveIso.hom.app (Chains.obj P) := by
  simp [sdTwiceNerveIso]

private def leftEndpoint : S.{u} ⋙ S ⟶ S :=
  whiskerRight sdLastVertex S ≫ S.leftUnitor.hom

private def rightEndpoint : S.{u} ⋙ S ⟶ S :=
  whiskerLeft S sdLastVertex ≫ S.rightUnitor.hom

private abbrev cylinderFunctor := tensorRight (Δ[1] : SSet.{u})

private def chainCylinders : (Chains.{u} ⋙ Chains ⋙ Nerve) ⋙ cylinderFunctor ⟶ Chains ⋙ Nerve where
  app P := nestedChainMaximumCylinder P
  naturality _ _ f := nestedChainMaximumCylinder_naturality f.hom

private def nerveCylinders : Nerve.{u} ⋙ ((S ⋙ S) ⋙ cylinderFunctor) ⟶ Nerve ⋙ S :=
  (Functor.associator Nerve (S ⋙ S) cylinderFunctor).inv ≫
    (isoWhiskerRight sdTwiceNerveIso cylinderFunctor).hom ≫ chainCylinders ≫ sdPosetNerveIso.inv

private theorem leftEndpoint_nerve (P : PartOrd.{u}) :
    SSet.ι₀ ≫ nerveCylinders.app P = leftEndpoint.app (Nerve.obj P) := by
  change ι₀ ≫ (sdTwiceNerveIso.hom.app P ▷ Δ[1]) ≫ nestedChainMaximumCylinder P ≫
    sdPosetNerveIso.inv.app P = SSet.sd.map (sdLastVertex.app (Nerve.obj P))
  erw [ι₀_comp_assoc, ← Category.assoc ι₀ (nestedChainMaximumCylinder P),
    nestedChainMaximumCylinder_zero]
  erw [← Category.assoc (sdTwiceNerveIso.hom.app P) (Nerve.map (Chains.map (maxHom P)))]
  apply ((sdPosetNerveIso.app P).comp_inv_eq).mpr
  rw [sdTwiceNerveIso_hom, sdLastVertex_on_nerve, SSet.sd.map_comp, Category.assoc]
  change SSet.sd.map (sdPosetNerveIso.hom.app P) ≫
      sdPosetNerveIso.hom.app (Chains.obj P) ≫ Nerve.map (Chains.map (maxHom P)) = _
  erw [Category.assoc (SSet.sd.map (sdPosetNerveIso.hom.app P))]
  exact congrArg (fun k ↦ SSet.sd.map (sdPosetNerveIso.hom.app P) ≫ k)
    (sdPosetNerveIso.hom.naturality (maxHom P)).symm

private theorem rightEndpoint_nerve (P : PartOrd.{u}) :
    SSet.ι₁ ≫ nerveCylinders.app P = rightEndpoint.app (Nerve.obj P) := by
  change ι₁ ≫ (sdTwiceNerveIso.hom.app P ▷ Δ[1]) ≫ nestedChainMaximumCylinder P ≫
    sdPosetNerveIso.inv.app P = sdLastVertex.app (S.obj (Nerve.obj P))
  erw [ι₁_comp_assoc, ← Category.assoc ι₁ (nestedChainMaximumCylinder P),
    nestedChainMaximumCylinder_one]
  erw [← Category.assoc (sdTwiceNerveIso.hom.app P) (Nerve.map (maxHom (Chains.obj P)))]
  apply ((sdPosetNerveIso.app P).comp_inv_eq).mpr
  rw [sdTwiceNerveIso_hom]
  change SSet.sd.map (sdPosetNerveIso.hom.app P) ≫
    (sdPosetNerveIso.hom.app (Chains.obj P) ≫ Nerve.map (maxHom (Chains.obj P))) = _
  rw [← sdLastVertex_on_nerve (Chains.obj P)]
  exact sdLastVertex.naturality (sdPosetNerveIso.hom.app P)

private def stdSimplexNerveIso : standard.{u} ≅ SimplexCategory.toPartOrd ⋙ Nerve :=
  NatIso.ofComponents (fun n ↦ SSet.stdSimplex.isoNerve n.len) (fun f ↦ by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))

private abbrev doubleSd := S.{u} ⋙ S
private abbrev cylinderSource := doubleSd.{u} ⋙ cylinderFunctor
private abbrev subdividedCylinder := S.{u} ⋙ cylinderFunctor

private def standardCylinders : standard.{u} ⋙ cylinderSource ⟶ standard ⋙ S :=
  whiskerRight stdSimplexNerveIso.hom cylinderSource ≫
    (Functor.associator _ _ _).hom ≫
    whiskerLeft SimplexCategory.toPartOrd nerveCylinders ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight stdSimplexNerveIso.inv S

private def cylinderLanIso : SimplexCategory.sd ⋙ subdividedCylinder.{u} ≅
    standard ⋙ cylinderSource :=
  isoWhiskerRight SSet.stdSimplex.sdIso.symm subdividedCylinder ≪≫
    Functor.associator standard S subdividedCylinder

private instance : cylinderSource.{u}.IsLeftKanExtension cylinderLanIso.hom := by
  change (S ⋙ subdividedCylinder).IsLeftKanExtension
    (whiskerRight SSet.stdSimplex.sdIso.inv subdividedCylinder ≫
      (Functor.associator standard S subdividedCylinder).hom)
  exact PreservesLeftKanExtension.preserves (G := subdividedCylinder.{u})
    S.{u} SSet.stdSimplex.sdIso.{u}.inv

private def subdivisionCylinder : cylinderSource.{u} ⟶ S :=
  cylinderSource.descOfIsLeftKanExtension cylinderLanIso.hom S
    (cylinderLanIso.hom ≫ standardCylinders)

private theorem subdivisionCylinder_standard (n : SimplexCategory) :
    subdivisionCylinder.{u}.app (standard.obj n) = standardCylinders.app n := by
  apply (cancel_epi (cylinderLanIso.{u}.hom.app n)).mp
  exact descOfIsLeftKanExtension_fac_app _ _ _ _ n

private def doubleLanIso : SimplexCategory.sd ⋙ S.{u} ≅ standard ⋙ doubleSd :=
  isoWhiskerRight SSet.stdSimplex.sdIso.symm S ≪≫ Functor.associator standard S S

private instance : doubleSd.{u}.IsLeftKanExtension doubleLanIso.hom := by
  change (S ⋙ S).IsLeftKanExtension
    (whiskerRight SSet.stdSimplex.sdIso.inv S ≫ (Functor.associator standard S S).hom)
  exact PreservesLeftKanExtension.preserves (G := S.{u}) S.{u} SSet.stdSimplex.sdIso.{u}.inv

private def endpointZero : doubleSd.{u} ⟶ cylinderSource where
  app _ := ι₀
  naturality _ _ f := (ι₀_comp (doubleSd.map f)).symm

private def endpointOne : doubleSd.{u} ⟶ cylinderSource where
  app _ := ι₁
  naturality _ _ f := (ι₁_comp (doubleSd.map f)).symm

private theorem zero_standard (n : SimplexCategory) :
    ι₀ ≫ standardCylinders.{u}.app n = leftEndpoint.app (standard.obj n) := by
  let e := stdSimplexNerveIso.{u}.app n
  let P := Ordinal n
  change ι₀ ≫ ((doubleSd.map e.hom) ▷ Δ[1]) ≫ nerveCylinders.app P ≫
    SSet.sd.map e.inv = leftEndpoint.app (standard.obj n)
  rw [ι₀_comp_assoc, ← Category.assoc ι₀ (nerveCylinders.app P), leftEndpoint_nerve]
  erw [leftEndpoint.naturality_assoc]
  rw [← SSet.sd.map_comp, e.hom_inv_id, SSet.sd.map_id, Category.comp_id]

private theorem one_standard (n : SimplexCategory) :
    ι₁ ≫ standardCylinders.{u}.app n = rightEndpoint.app (standard.obj n) := by
  let e := stdSimplexNerveIso.{u}.app n
  let P := Ordinal n
  change ι₁ ≫ ((doubleSd.map e.hom) ▷ Δ[1]) ≫ nerveCylinders.app P ≫
    SSet.sd.map e.inv = rightEndpoint.app (standard.obj n)
  rw [ι₁_comp_assoc, ← Category.assoc ι₁ (nerveCylinders.app P), rightEndpoint_nerve]
  erw [rightEndpoint.naturality_assoc]
  rw [← SSet.sd.map_comp, e.hom_inv_id, SSet.sd.map_id, Category.comp_id]

private theorem subdivisionCylinder_zero : endpointZero.{u} ≫ subdivisionCylinder = leftEndpoint := by
  apply Functor.hom_ext_of_isLeftKanExtension doubleSd doubleLanIso.hom
  apply NatTrans.ext
  funext n
  change doubleLanIso.hom.app n ≫ (ι₀ ≫ subdivisionCylinder.app (standard.obj n)) =
    doubleLanIso.hom.app n ≫ leftEndpoint.app (standard.obj n)
  rw [subdivisionCylinder_standard, zero_standard]

private theorem subdivisionCylinder_one : endpointOne.{u} ≫ subdivisionCylinder = rightEndpoint := by
  apply Functor.hom_ext_of_isLeftKanExtension doubleSd doubleLanIso.hom
  apply NatTrans.ext
  funext n
  change doubleLanIso.hom.app n ≫ (ι₁ ≫ subdivisionCylinder.app (standard.obj n)) =
    doubleLanIso.hom.app n ≫ rightEndpoint.app (standard.obj n)
  rw [subdivisionCylinder_standard, one_standard]

/-- The two last-vertex maps from the double subdivision are homotopic. -/
def sdLastVertexHomotopy (X : SSet.{u}) :
    SSet.Homotopy (SSet.sd.map (sdLastVertex.app X)) (sdLastVertex.app (SSet.sd.obj X)) :=
  simplicialHomotopyOfCylinder (subdivisionCylinder.app X)
    (by
      have h := congrArg (fun T ↦ T.app X) subdivisionCylinder_zero
      change ι₀ ≫ subdivisionCylinder.app X = SSet.sd.map (sdLastVertex.app X) ≫ 𝟙 _ at h
      exact h.trans (Category.comp_id _))
    (by
      have h := congrArg (fun T ↦ T.app X) subdivisionCylinder_one
      change ι₁ ≫ subdivisionCylinder.app X = sdLastVertex.app (SSet.sd.obj X) ≫ 𝟙 _ at h
      exact h.trans (Category.comp_id _))

-- Subdivision of the cylinder projects to the subdivided source and the last vertex of the interval.
private def sdCylinder (A : SSet.{u}) :
    SSet.sd.obj (A ⊗ Δ[1]) ⟶ SSet.sd.obj A ⊗ Δ[1] :=
  lift (SSet.sd.map (fst A Δ[1])) (SSet.sd.map (snd A Δ[1]) ≫ sdLastVertex.app Δ[1])

private theorem sdCylinder_endpoint {A : SSet.{u}} (e : A ⟶ A ⊗ Δ[1])
    (x : (Δ[1] : SSet.{u}) _⦋0⦌) (hf : e ≫ fst A Δ[1] = 𝟙 A)
    (hs : e ≫ snd A Δ[1] = SSet.const x) :
    SSet.sd.map e ≫ sdCylinder A = lift (𝟙 (SSet.sd.obj A)) (SSet.const x) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, sdCylinder, lift_fst]
    rw [← SSet.sd.map_comp, hf]
    exact SSet.sd.map_id _
  · simp only [Category.assoc, sdCylinder, lift_snd]
    rw [← SSet.sd.map_comp_assoc, hs, sdLastVertex.naturality]
    exact SSet.comp_const _ _

private theorem sdCylinder_zero (A : SSet.{u}) :
    SSet.sd.map SSet.ι₀ ≫ sdCylinder A = SSet.ι₀ :=
  sdCylinder_endpoint SSet.ι₀ _ (SSet.ι₀_fst A) (SSet.ι₀_snd A)

private theorem sdCylinder_one (A : SSet.{u}) :
    SSet.sd.map SSet.ι₁ ≫ sdCylinder A = SSet.ι₁ :=
  sdCylinder_endpoint SSet.ι₁ _ (SSet.ι₁_fst A) (SSet.ι₁_snd A)

/-- A homotopy of maps out of subdivision gives a homotopy of their adjuncts. -/
def exHomotopyOfSubdivision {A Y : SSet.{u}} {f g : SSet.sd.obj A ⟶ Y} (H : SSet.Homotopy f g) :
    SSet.Homotopy (SSet.sdExAdjunction.homEquiv A Y f) (SSet.sdExAdjunction.homEquiv A Y g) := by
  refine simplicialHomotopyOfCylinder
    (SSet.sdExAdjunction.homEquiv (A ⊗ Δ[1]) Y (sdCylinder A ≫ H.h)) ?_ ?_
  · rw [← SSet.sdExAdjunction.homEquiv_naturality_left, ← Category.assoc, sdCylinder_zero, H.h₀]
  · rw [← SSet.sdExAdjunction.homEquiv_naturality_left, ← Category.assoc, sdCylinder_one, H.h₁]

private theorem sdMap_exUnit_counit (Y : SSet.{u}) :
    SSet.sd.map (exUnit.app Y) ≫ SSet.sdExAdjunction.counit.app Y = sdLastVertex.app Y :=
  exUnit_adjoint Y

private theorem exTransitionHomotopy_of_sdHomotopy (X : SSet.{u})
    (H : SSet.Homotopy (SSet.sd.map (sdLastVertex.app (SSet.ex.obj X)))
      (sdLastVertex.app (SSet.sd.obj (SSet.ex.obj X)))) :
    Nonempty (SSet.Homotopy (exUnit.app (SSet.ex.obj X)) (SSet.ex.map (exUnit.app X))) := by
  let adj := SSet.sdExAdjunction.{u}
  let ε : SSet.sd.obj (SSet.ex.obj X) ⟶ X := adj.counit.app X
  have hε : adj.homEquiv (SSet.ex.obj X) X ε = 𝟙 _ := by
    apply (adj.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, adj.homEquiv_counit, SSet.sd.map_id, Category.id_comp]
  obtain ⟨K⟩ := KanHomotopyCategory.homotopy_postcomp H ε
  have K' := exHomotopyOfSubdivision K
  change SSet.Homotopy
    (adj.homEquiv _ _ (SSet.sd.map (sdLastVertex.app (SSet.ex.obj X)) ≫ ε))
    (adj.homEquiv _ _ (sdLastVertex.app (SSet.sd.obj (SSet.ex.obj X)) ≫ ε)) at K'
  have hNat : SSet.sd.map ε ≫ sdLastVertex.app X =
      sdLastVertex.app (SSet.sd.obj (SSet.ex.obj X)) ≫ ε := sdLastVertex.naturality ε
  rw [adj.homEquiv_naturality_left] at K'
  erw [hε, Category.comp_id, ← hNat] at K'
  have hMate : SSet.sd.map ε ≫ sdLastVertex.app X =
      SSet.sd.map (ε ≫ exUnit.app X) ≫ adj.counit.app X := by
    rw [SSet.sd.map_comp, Category.assoc, sdMap_exUnit_counit X]
  have hMate' : SSet.sd.map ε ≫ sdLastVertex.app X =
      (adj.homEquiv (SSet.sd.obj (SSet.ex.obj X)) X).symm (ε ≫ exUnit.app X) := hMate
  rw [hMate', Equiv.apply_symm_apply] at K'
  have K'' := exHomotopyOfSubdivision K'
  change SSet.Homotopy (exUnit.app (SSet.ex.obj X)) (adj.homEquiv _ _ (ε ≫ exUnit.app X)) at K''
  erw [adj.homEquiv_naturality_right, hε, Category.id_comp] at K''
  exact ⟨K''⟩

/-- The two actual unit maps from one extension to two extensions are homotopic. -/
theorem exUnitHomotopy (X : SSet.{u}) :
    Nonempty (SSet.Homotopy (exUnit.app (SSet.ex.obj X)) (SSet.ex.map (exUnit.app X))) :=
  exTransitionHomotopy_of_sdHomotopy X (sdLastVertexHomotopy (SSet.ex.obj X))

end

end LeanFormalizations.Quasicategories
