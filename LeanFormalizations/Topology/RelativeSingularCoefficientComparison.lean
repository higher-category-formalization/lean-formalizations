module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

/-!
# Lifted integral coefficients for singular chains

Restriction of scalars from lifted integers to integers, followed by forgetting,
identifies the two lifted integral coefficient objects. The comparison on absolute
simplicial chains descends to the relative chains of a pair and induces a
comparison on relative homology.
-/

@[expose] public section

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace SSetPair

/-- View a module over the lifted integers as an additive commutative group. -/
noncomputable def liftedIntToAddCommGrp : ModuleCat.{u} (ULift.{u} ℤ) ⥤ AddCommGrpCat.{u} :=
  ModuleCat.restrictScalars (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom ⋙
    forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}

instance liftedIntToAddCommGrp_isEquivalence : liftedIntToAddCommGrp.{u}.IsEquivalence := by
  unfold liftedIntToAddCommGrp
  infer_instance

instance liftedIntToAddCommGrp_additive : liftedIntToAddCommGrp.{u}.Additive := by
  unfold liftedIntToAddCommGrp
  infer_instance

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rₘ" => ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Rₐ" => AddCommGrpCat.of (ULift.{u} ℤ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "F" => liftedIntToAddCommGrp.{u}

/-- The lifted integral regular module has the same underlying additive coefficient object. -/
noncomputable def liftedIntCoefficientIso : (F).obj Rₘ ≅ Rₐ := Iso.refl _

@[simp]
theorem liftedIntCoefficientIso_hom_apply (x : ULift.{u} ℤ) :
    liftedIntCoefficientIso.{u}.hom x = x := rfl

/-- The absolute simplicial chains compare naturally under the coefficient equivalence. -/
noncomputable def liftedIntAbsoluteChainIso :
    (SSet.chainComplexFunctor.{u} _).obj Rₘ ⋙ (F).mapHomologicalComplex (.down ℕ) ≅
      (SSet.chainComplexFunctor.{u} _).obj Rₐ :=
  SSet.chainComplexFunctorObjCompMapIso F Rₘ

/-- Under the absolute chain comparison, the summand indexed by a simplex keeps its label. -/
@[reassoc (attr := simp)]
theorem liftedIntAbsoluteChainIso_ι (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    (F).map (X.ιChainComplex (R := Rₘ) x) ≫
      (liftedIntAbsoluteChainIso.{u}.hom.app X).f n = X.ιChainComplex (R := Rₐ) x :=
  SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f X F x

set_option quotPrecheck false in
local notation "G" => (F).mapHomologicalComplex (ComplexShape.down ℕ)

private noncomputable def mappedChainCokernel (P : SSetPair.{u}) :
    IsColimit ((P.cokernelCoforkChainComplex Rₘ).map G) := by
  letI : (G).IsEquivalence := ((F).asEquivalence.mapHomologicalComplex _).isEquivalence_functor
  exact CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplex Rₘ) G

private noncomputable def comparedChainCofork (P : SSetPair.{u}) :
    CokernelCofork ((G).map (SSet.chainComplexMap P.hom Rₘ)) :=
  CokernelCofork.ofπ
    (liftedIntAbsoluteChainIso.{u}.hom.app P.right ≫ P.chainComplexπ Rₐ) (by
      have h : (G).map (SSet.chainComplexMap P.hom Rₘ) ≫
          liftedIntAbsoluteChainIso.{u}.hom.app P.right =
          liftedIntAbsoluteChainIso.{u}.hom.app P.left ≫ SSet.chainComplexMap P.hom Rₐ :=
        liftedIntAbsoluteChainIso.hom.naturality P.hom
      rw [← Category.assoc, h, Category.assoc, chainComplex_condition, comp_zero])

private noncomputable def comparedChainCokernel (P : SSetPair.{u}) :
    IsColimit (comparedChainCofork P) := by
  let e := liftedIntAbsoluteChainIso.{u}
  refine IsCokernel.ofIso (SSet.chainComplexMap P.hom Rₐ)
    (P.isColimitCokernelCoforkChainComplex Rₐ) (comparedChainCofork P)
    (e.app P.left).symm (e.app P.right).symm (Iso.refl _)
    (e.inv.naturality P.hom).symm ?_
  change e.inv.app P.right ≫ (e.hom.app P.right ≫ P.chainComplexπ Rₐ) =
    P.chainComplexπ Rₐ ≫ 𝟙 (P.chainComplex Rₐ)
  simp

private noncomputable def liftedIntRelativeChainAppIso (P : SSetPair.{u}) :
    (G).obj (P.chainComplex Rₘ) ≅ P.chainComplex Rₐ :=
  (mappedChainCokernel P).coconePointUniqueUpToIso (comparedChainCokernel P)

@[reassoc]
private theorem liftedIntRelativeChainAppIso_π (P : SSetPair.{u}) :
    (G).map (P.chainComplexπ Rₘ) ≫ (liftedIntRelativeChainAppIso P).hom =
      liftedIntAbsoluteChainIso.{u}.hom.app P.right ≫ P.chainComplexπ Rₐ :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (mappedChainCokernel P)
    (comparedChainCokernel P) WalkingParallelPair.one

/-- The relative simplicial chain comparison is natural in maps of pairs. -/
@[no_expose]
noncomputable def liftedIntRelativeChainIso :
    (chainComplexFunctor _).obj Rₘ ⋙ G ≅ (chainComplexFunctor _).obj Rₐ :=
  NatIso.ofComponents liftedIntRelativeChainAppIso (by
    intro P Q f
    change (G).map (chainComplexMap f Rₘ) ≫ (liftedIntRelativeChainAppIso Q).hom =
      (liftedIntRelativeChainAppIso P).hom ≫ chainComplexMap f Rₐ
    have hR : SSet.chainComplexMap f.hom.right Rₘ ≫ Q.chainComplexπ Rₘ =
        P.chainComplexπ Rₘ ≫ chainComplexMap f Rₘ :=
      ((chainComplexFunctorπ _).app Rₘ).naturality f
    have hA : SSet.chainComplexMap f.hom.right Rₐ ≫ Q.chainComplexπ Rₐ =
        P.chainComplexπ Rₐ ≫ chainComplexMap f Rₐ :=
      ((chainComplexFunctorπ _).app Rₐ).naturality f
    have h : (G).map (SSet.chainComplexMap f.hom.right Rₘ) ≫
        liftedIntAbsoluteChainIso.{u}.hom.app Q.right =
        liftedIntAbsoluteChainIso.{u}.hom.app P.right ≫ SSet.chainComplexMap f.hom.right Rₐ :=
      liftedIntAbsoluteChainIso.hom.naturality f.hom.right
    let : Epi ((G).map (P.chainComplexπ Rₘ)) := Cofork.IsColimit.epi (mappedChainCokernel P)
    apply (cancel_epi ((G).map (P.chainComplexπ Rₘ))).mp
    calc
      _ = (G).map (SSet.chainComplexMap f.hom.right Rₘ) ≫
          liftedIntAbsoluteChainIso.{u}.hom.app Q.right ≫ Q.chainComplexπ Rₐ := by
        rw [← Category.assoc, ← (G).map_comp, ← hR, (G).map_comp, Category.assoc,
          liftedIntRelativeChainAppIso_π]
      _ = _ := by
        rw [← Category.assoc, h, Category.assoc, hA, liftedIntRelativeChainAppIso_π_assoc])

/-- The relative comparison commutes with quotienting the absolute chains. -/
@[reassoc]
theorem liftedIntRelativeChainIso_π (P : SSetPair.{u}) :
    (G).map (P.chainComplexπ Rₘ) ≫ liftedIntRelativeChainIso.{u}.hom.app P =
      liftedIntAbsoluteChainIso.{u}.hom.app P.right ≫ P.chainComplexπ Rₐ :=
  liftedIntRelativeChainAppIso_π P

/-- The relative chain comparison sends each projected simplex summand to the same label. -/
@[reassoc]
theorem liftedIntRelativeChainIso_ι (P : SSetPair.{u}) {n : ℕ} (x : P.right _⦋n⦌) :
    (F).map (P.right.ιChainComplex (R := Rₘ) x ≫ (P.chainComplexπ Rₘ).f n) ≫
      (liftedIntRelativeChainIso.{u}.hom.app P).f n =
    P.right.ιChainComplex (R := Rₐ) x ≫ (P.chainComplexπ Rₐ).f n := by
  have h := congrArg (fun g => HomologicalComplex.Hom.f g n) (liftedIntRelativeChainIso_π P)
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at h
  rw [(F).map_comp, Category.assoc, h, liftedIntAbsoluteChainIso_ι_assoc]
  rfl

/-- The degree-`n` relative homology comparison is natural in maps of pairs. -/
noncomputable def liftedIntRelativeHomologyIso (n : ℕ) :
    homologyFunctor Rₘ n ⋙ F ≅ homologyFunctor Rₐ n :=
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.down ℕ) n
  let h :
      HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) n ⋙ F ≅ G ⋙ H :=
    Functor.isoWhiskerLeft (HomologicalComplex.shortComplexFunctor _ _ n)
      (ShortComplex.homologyFunctorIso F).symm
  Functor.isoWhiskerLeft ((chainComplexFunctor _).obj Rₘ) h ≪≫
    Functor.isoWhiskerRight liftedIntRelativeChainIso.{u} H

end SSetPair
