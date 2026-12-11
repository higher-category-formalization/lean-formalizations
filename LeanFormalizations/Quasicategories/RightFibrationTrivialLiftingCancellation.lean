module

public import LeanFormalizations.Quasicategories.LeftRightFibrations

import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.CartesianFibrations
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint
import LeanFormalizations.InfinityCosmos.LeibnizCotensor

/-!
# Cancellation of trivial Kan lifting

All-monomorphism lifting for a right fibration follows when its composite
with a trivial fibration also has all-monomorphism lifting. A lift over
the composite can be adjusted by lifting a path in the actual relative
function space. All-monomorphism lifting also descends past precomposition
by a map with the same lifting property.

[HTT Proposition 2.4.1.7 proof](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L123-L132)
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private theorem exists_edge_over_constant_of_rlp_monomorphisms
    {X Y : SSet.{u}} (p : X ⟶ Y) (hp : (monomorphisms SSet.{u}).rlp p)
    (x₀ x₁ : (Δ[0] : SSet.{u}) ⟶ X) (y : (Δ[0] : SSet.{u}) ⟶ Y)
    (h₀ : x₀ ≫ p = y) (h₁ : x₁ ≫ p = y) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ (1 : Fin 2) ≫ e = x₀ ∧
      stdSimplex.δ (0 : Fin 2) ≫ e = x₁ ∧ e ≫ p = stdSimplex.isTerminalObj₀.from _ ≫ y := by
  let b := boundaryOneOfVertices (yonedaEquiv x₀) (yonedaEquiv x₁)
  let base := stdSimplex.isTerminalObj₀.from Δ[1] ≫ y
  let sq : CommSq b (boundary 1).ι p base := ⟨by
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc, boundaryOneOfVertices_face, ← Category.assoc, boundary.ι_ι]
    have h : stdSimplex.δ i ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    dsimp only [base]
    rw [← Category.assoc, h, Category.id_comp]
    split_ifs <;> assumption⟩
  obtain ⟨e⟩ := ((hp _ inferInstance).sq_hasLift sq).exists_lift
  refine ⟨e.l, ?_, ?_, e.fac_right⟩
  · rw [← boundary.ι_ι, Category.assoc, e.fac_left, boundaryOneOfVertices_face]
    rfl
  · rw [← boundary.ι_ι, Category.assoc, e.fac_left, boundaryOneOfVertices_face]
    rfl


private theorem functionSpaceDiagramPoint_bijective (A X : SSet.{u}) :
    Function.Bijective (fun f : A ⟶ X ↦ functionSpaceDiagramPoint f) :=
  ((functionSpaceVertexEquiv A X).trans SSet.yonedaEquiv.symm).bijective

private theorem functionSpaceDiagramPoint_pre {A B X : SSet.{u}} (i : A ⟶ B) (g : B ⟶ X) :
    functionSpaceDiagramPoint g ≫ (pre i).app X = functionSpaceDiagramPoint (i ≫ g) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
    (functionSpaceVertexEquiv_pre i g)

private theorem functionSpaceDiagramPoint_post {A X Y : SSet.{u}} (f : A ⟶ X) (p : X ⟶ Y) :
    functionSpaceDiagramPoint f ≫ (ihom A).map p = functionSpaceDiagramPoint (f ≫ p) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
    (functionSpaceVertexEquiv_post f p)

/-- If a right fibration becomes trivial after composing with a trivial
fibration, it already lifts against every monomorphism. -/
theorem rlp_monomorphisms_of_rightFibrations_of_rlp_comp {X Y Z : SSet.{u}}
    (q : X ⟶ Y) (p : Y ⟶ Z) (hq : rightFibrations q)
    (hp : (monomorphisms SSet.{u}).rlp p)
    (hqp : (monomorphisms SSet.{u}).rlp (q ≫ p)) :
    (monomorphisms SSet.{u}).rlp q := by
  intro A B i hi
  let : Mono i := hi
  refine ⟨fun {a g} sq ↦ ?_⟩
  have over : CommSq a i (q ≫ p) (g ≫ p) := ⟨by erw [← Category.assoc, sq.w, Category.assoc]⟩
  obtain ⟨l⟩ := ((hqp i hi).sq_hasLift over).exists_lift
  let P := Functor.PullbackObjObj.ofHasPullback internalHom i p
  let Q := Functor.PullbackObjObj.ofHasPullback internalHom i q
  have pF : P.π ≫ P.fst = (pre i).app Y := P.π_fst
  have pS : P.π ≫ P.snd = (ihom B).map p := P.π_snd
  have qF : Q.π ≫ Q.fst = (pre i).app X := Q.π_fst
  have qS : Q.π ≫ Q.snd = (ihom B).map q := Q.π_snd
  let v₀ := functionSpaceDiagramPoint g
  let v₁ := functionSpaceDiagramPoint (l.l ≫ q)
  let u₀ := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})
  have hv₀ : v₀ ≫ (pre i).app Y = functionSpaceDiagramPoint (a ≫ q) := by
    dsimp only [v₀]
    erw [functionSpaceDiagramPoint_pre, sq.w]
  have hv₁ : v₁ ≫ (pre i).app Y = functionSpaceDiagramPoint (a ≫ q) := by
    dsimp only [v₁]
    erw [functionSpaceDiagramPoint_pre, ← Category.assoc, l.fac_left]
  have hmid : v₁ ≫ P.π = v₀ ≫ P.π := by
    apply P.hom_ext
    · erw [Category.assoc v₁ P.π P.fst, Category.assoc v₀ P.π P.fst, pF]
      exact hv₁.trans hv₀.symm
    · erw [Category.assoc v₁ P.π P.snd, Category.assoc v₀ P.π P.snd, pS]
      change v₁ ≫ (ihom B).map p = v₀ ≫ (ihom B).map p
      dsimp only [v₀, v₁]
      erw [functionSpaceDiagramPoint_post, functionSpaceDiagramPoint_post,
        Category.assoc, l.fac_right]
  obtain ⟨H, h₀, h₁, hH⟩ := exists_edge_over_constant_of_rlp_monomorphisms P.π
    (rlp_monomorphisms_leibnizCotensor hp P) v₀ v₁ (v₀ ≫ P.π) rfl hmid
  have hCompat : (u₀ ≫ functionSpaceDiagramPoint a) ≫ (ihom A).map q =
      H ≫ (pre i).app Y := by
    have hProjected := congrArg (· ≫ P.fst) hH
    change (H ≫ P.π) ≫ P.fst = (u₀ ≫ v₀ ≫ P.π) ≫ P.fst at hProjected
    erw [Category.assoc H P.π P.fst, Category.assoc u₀ (v₀ ≫ P.π) P.fst,
      Category.assoc v₀ P.π P.fst, pF] at hProjected
    erw [Category.assoc, functionSpaceDiagramPoint_post, ← hv₀, ← hProjected]
    rfl
  let Htarget := Q.isPullback.lift (u₀ ≫ functionSpaceDiagramPoint a) H hCompat
  have htFst : Htarget ≫ Q.fst = u₀ ≫ functionSpaceDiagramPoint a :=
    Q.isPullback.lift_fst _ _ _
  have htSnd : Htarget ≫ Q.snd = H := Q.isPullback.lift_snd _ _ _
  have hAtTerminal : functionSpaceDiagramPoint l.l ≫ Q.π =
      stdSimplex.δ (0 : Fin 2) ≫ Htarget := by
    apply Q.hom_ext
    · erw [Category.assoc (functionSpaceDiagramPoint l.l) Q.π Q.fst,
        Category.assoc (stdSimplex.δ (0 : Fin 2)) Htarget Q.fst, qF, htFst]
      change functionSpaceDiagramPoint l.l ≫ (pre i).app X =
        stdSimplex.δ (0 : Fin 2) ≫ u₀ ≫ functionSpaceDiagramPoint a
      erw [functionSpaceDiagramPoint_pre, l.fac_left, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ (0 : Fin 2) ≫ u₀) (𝟙 _), Category.id_comp]
    · erw [Category.assoc (functionSpaceDiagramPoint l.l) Q.π Q.snd,
        Category.assoc (stdSimplex.δ (0 : Fin 2)) Htarget Q.snd, qS, htSnd]
      change functionSpaceDiagramPoint l.l ≫ (ihom B).map q = stdSimplex.δ (0 : Fin 2) ≫ H
      erw [functionSpaceDiagramPoint_post, h₁]
  have hqFun := rightFibrations_internalHomComparison hq Q
  obtain ⟨K, _, hK, _⟩ := (cartesianFibrations_of_rightFibrations Q.π hqFun).2
    (functionSpaceDiagramPoint l.l) Htarget hAtTerminal
  obtain ⟨w, hw⟩ := (functionSpaceDiagramPoint_bijective B X).2 (stdSimplex.δ (1 : Fin 2) ≫ K)
  change functionSpaceDiagramPoint w = stdSimplex.δ (1 : Fin 2) ≫ K at hw
  refine CommSq.HasLift.mk' ⟨w, ?_, ?_⟩
  · apply (functionSpaceDiagramPoint_bijective A X).1
    have he := congrArg (fun m ↦ (stdSimplex.δ (1 : Fin 2) ≫ m) ≫ Q.fst) hK
    change (stdSimplex.δ (1 : Fin 2) ≫ (K ≫ Q.π)) ≫ Q.fst =
      (stdSimplex.δ (1 : Fin 2) ≫ Htarget) ≫ Q.fst at he
    erw [Category.assoc (stdSimplex.δ (1 : Fin 2)) (K ≫ Q.π) Q.fst,
      Category.assoc K Q.π Q.fst, qF,
      Category.assoc (stdSimplex.δ (1 : Fin 2)) Htarget Q.fst, htFst,
      ← Category.assoc (stdSimplex.δ (1 : Fin 2)) K, ← hw, functionSpaceDiagramPoint_pre,
      ← Category.assoc (stdSimplex.δ (1 : Fin 2)) u₀,
      stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ (1 : Fin 2) ≫ u₀) (𝟙 _), Category.id_comp] at he
    exact he
  · apply (functionSpaceDiagramPoint_bijective B Y).1
    have he := congrArg (fun m ↦ (stdSimplex.δ (1 : Fin 2) ≫ m) ≫ Q.snd) hK
    change (stdSimplex.δ (1 : Fin 2) ≫ (K ≫ Q.π)) ≫ Q.snd =
      (stdSimplex.δ (1 : Fin 2) ≫ Htarget) ≫ Q.snd at he
    erw [Category.assoc (stdSimplex.δ (1 : Fin 2)) (K ≫ Q.π) Q.snd,
      Category.assoc K Q.π Q.snd, qS,
      Category.assoc (stdSimplex.δ (1 : Fin 2)) Htarget Q.snd, htSnd,
      ← Category.assoc (stdSimplex.δ (1 : Fin 2)) K, ← hw,
      functionSpaceDiagramPoint_post, h₀] at he
    exact he

/-- Trivial simplicial lifting descends to the second map when the first
map and the composite lift against all monomorphisms. -/
theorem rlp_monomorphisms_of_rlp_precomp {X Y Z : SSet.{u}} (q : X ⟶ Y) (p : Y ⟶ Z)
    (hq : (monomorphisms SSet.{u}).rlp q) (hqp : (monomorphisms SSet.{u}).rlp (q ≫ p)) :
    (monomorphisms SSet.{u}).rlp p := by
  intro A B i hi
  refine ⟨fun {a g} sq ↦ ?_⟩
  let start : CommSq (initial.to X) (initial.to A) q a := ⟨initial.hom_ext _ _⟩
  obtain ⟨k⟩ := ((hq (initial.to A) (monomorphisms.infer_property _)).sq_hasLift start).exists_lift
  let over : CommSq k.l i (q ≫ p) g :=
    ⟨by rw [← Category.assoc, k.fac_right, sq.w]⟩
  obtain ⟨l⟩ := ((hqp i hi).sq_hasLift over).exists_lift
  exact CommSq.HasLift.mk' ⟨l.l ≫ q, by rw [← Category.assoc, l.fac_left, k.fac_right],
    (Category.assoc _ _ _).trans l.fac_right⟩

end LeanFormalizations.Quasicategories
