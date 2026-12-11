module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplexGluing

/-!
# Functoriality of the covariant mapping simplex

A natural transformation of diagrams acts on the fiber coordinate of each
simplex. The induced map commutes with base change and with the product map
from the initial fiber. This is the covariant form of the functoriality in
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L398-L402).
-/

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

set_option backward.isDefEq.respectTransparency false in
/-- The induced map retains the base simplex and applies the component at its first vertex. -/
@[expose] def covariantMappingSimplexDiagramMap {n : ℕ} {A B : Fin (n + 1) ⥤ SSet.{u}}
    (η : A ⟶ B) : covariantMappingSimplex A ⟶ covariantMappingSimplex B where
  app d := ↾fun ⟨f, x⟩ ↦ ⟨f, (η.app (f.toOrderHom 0)).app d x⟩
  naturality {d d'} r := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, x⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    let i := f.toOrderHom 0
    let j := (r.unop ≫ f).toOrderHom 0
    let a := covariantMappingSimplexFirstVertexMap r f
    change (η.app j).app d' ((A.map a).app d' ((A.obj i).map r x)) =
      (B.map a).app d' ((B.obj i).map r ((η.app i).app d x))
    have h := congrArg (fun k : A.obj i ⟶ B.obj j ↦ k.app d') (η.naturality a)
    calc
      _ = (B.map a).app d' ((η.app i).app d' ((A.obj i).map r x)) :=
        ConcreteCategory.congr_hom h ((A.obj i).map r x)
      _ = _ := congrArg ((B.map a).app d') (ConcreteCategory.congr_hom ((η.app i).naturality r) x)

@[simp]
theorem covariantMappingSimplexDiagramMap_id {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) :
    covariantMappingSimplexDiagramMap (𝟙 A) = 𝟙 (covariantMappingSimplex A) := by
  ext d x
  rcases x with ⟨f, x⟩
  rfl

@[simp]
theorem covariantMappingSimplexDiagramMap_comp {n : ℕ} {A B C : Fin (n + 1) ⥤ SSet.{u}}
    (η : A ⟶ B) (θ : B ⟶ C) :
    covariantMappingSimplexDiagramMap (η ≫ θ) =
      covariantMappingSimplexDiagramMap η ≫ covariantMappingSimplexDiagramMap θ := by
  ext d x
  rcases x with ⟨f, x⟩
  rfl

@[reassoc (attr := simp)]
theorem covariantMappingSimplexDiagramMap_projection {n : ℕ} {A B : Fin (n + 1) ⥤ SSet.{u}}
    (η : A ⟶ B) :
    covariantMappingSimplexDiagramMap η ≫ covariantMappingSimplexProjection B =
      covariantMappingSimplexProjection A := by
  ext d x
  rcases x with ⟨f, x⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A map induced by a diagram transformation commutes with restriction along a simplex operator. -/
@[reassoc]
theorem covariantMappingSimplexMap_diagramMap {m n : ℕ} {A B : Fin (n + 1) ⥤ SSet.{u}}
    (η : A ⟶ B) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    covariantMappingSimplexMap A g ≫ covariantMappingSimplexDiagramMap η =
      covariantMappingSimplexDiagramMap (Functor.whiskerLeft g.toOrderHom.toFunctor η) ≫
        covariantMappingSimplexMap B g := by
  ext d x
  rcases x with ⟨f, x⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The initial product map commutes with a diagram transformation and its initial component. -/
@[reassoc]
theorem covariantMappingSimplexInitialProductMap_diagramMap {n : ℕ}
    {A B : Fin (n + 1) ⥤ SSet.{u}} (η : A ⟶ B) :
    covariantMappingSimplexInitialProductMap A ≫ covariantMappingSimplexDiagramMap η =
      (η.app 0 ▷ (Δ[n] : SSet.{u})) ≫ covariantMappingSimplexInitialProductMap B := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  let f := stdSimplex.objEquiv t
  let i := f.toOrderHom 0
  let a : 0 ⟶ i := homOfLE (Fin.zero_le i)
  change (covariantMappingSimplexDiagramMap η).app d
      ((covariantMappingSimplexInitialProductMap A).app d (x, t)) =
    (covariantMappingSimplexInitialProductMap B).app d ((η.app 0).app d x, t)
  rw [covariantMappingSimplexInitialProductMap_app, covariantMappingSimplexInitialProductMap_app]
  have h := congrArg (fun k : A.obj 0 ⟶ B.obj i ↦ k.app d) (η.naturality a)
  exact congrArg (Sigma.mk f) (ConcreteCategory.congr_hom h x)

end LeanFormalizations.Quasicategories
