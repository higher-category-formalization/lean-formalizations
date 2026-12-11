module

public import LeanFormalizations.Quasicategories.EquivalenceCoreKan
public import LeanFormalizations.Quasicategories.Isofibrations

import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.LastOuterHornFilling
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Kan fibrations of equivalence cores

An isofibration with quasicategory base induces an ordinary Kan fibration on
the equivalence cores. For higher horns, fill in the ambient quasicategory and
use the core-membership criterion. For either one-horn, extend the prescribed
base edge to the walking isomorphism and use isofibration lifting there.

See Riehl–Verity, Definition 1.1.17, Proposition 1.1.18, and Theorem D.5.1,
and Brendan Murphy's [Apache-2.0 Atoms core map theorem](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/KanComplex.lean#L181-L194)
at `e37fd87c8cbf74b8447e5bdc11080afe75447019`. The degree-one argument here
uses the coherent interval and its endpoint exchange directly.
-/

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private theorem ambientSquare_of_coreMap {A B X Y : SSet.{u}} {q : X ⟶ Y}
    {a : A ⟶ (equivalenceCore X : SSet.{u})} {b : B ⟶ (equivalenceCore Y : SSet.{u})}
    {j : A ⟶ B} (sq : CommSq a j (equivalenceCoreMap q) b) :
    CommSq (a ≫ (equivalenceCore X).ι) j q (b ≫ (equivalenceCore Y).ι) := ⟨by
  rw [Category.assoc, ← equivalenceCoreMap_ι, ← Category.assoc, sq.w, Category.assoc]⟩

private theorem hasLift_coreMap_of_simplex {A X Y : SSet.{u}} {q : X ⟶ Y} {n : ℕ}
    {a : A ⟶ (equivalenceCore X : SSet.{u})}
    {b : (Δ[n] : SSet.{u}) ⟶ (equivalenceCore Y : SSet.{u})} {j : A ⟶ Δ[n]}
    (sq : CommSq a j (equivalenceCoreMap q) b) (l : (Δ[n] : SSet.{u}) ⟶ X)
    (hLeft : j ≫ l = a ≫ (equivalenceCore X).ι) (hRight : l ≫ q = b ≫ (equivalenceCore Y).ι)
    (hMem : yonedaEquiv l ∈ (equivalenceCore X).obj (op ⦋n⦌)) : sq.HasLift := by
  have hRange : Subcomplex.range l ≤ equivalenceCore X := by
    rwa [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  refine ⟨⟨⟨Subcomplex.lift l hRange, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (equivalenceCore X).ι, Category.assoc, Subcomplex.lift_ι, hLeft]
  · rw [← cancel_mono (equivalenceCore Y).ι]
    simp only [Category.assoc, equivalenceCoreMap_ι, Subcomplex.lift_ι_assoc, hRight]

private theorem hasLift_coreMap_higherHorn {X Y : SSet.{u}} [Y.Quasicategory]
    (q : X ⟶ Y) [InnerFibration q] (n d : ℕ) (hd : 0 + n = d) (i : Fin (d + 3))
    {a : (Λ[d + 2, i] : SSet.{u}) ⟶ (equivalenceCore X : SSet.{u})}
    {b : (Δ[d + 2] : SSet.{u}) ⟶ (equivalenceCore Y : SSet.{u})}
    (sq : CommSq a (horn (d + 2) i).ι (equivalenceCoreMap q) b) : sq.HasLift := by
  subst d
  let : X.Quasicategory := quasicategory_of_innerFibration q
  let sq' := ambientSquare_of_coreMap sq
  have hInv (e : (Δ[1] : SSet.{u}) ⟶ Λ[0 + n + 2, i]) :
      Nonempty (Edge.mk' (yonedaEquiv (e ≫ a ≫ (equivalenceCore X).ι))).InvStruct := by
    rw [← Category.assoc, yonedaEquiv_comp]
    exact edge_mem_equivalenceCore_iff.mp (yonedaEquiv (e ≫ a)).2
  have hLift : sq'.HasLift := by
    by_cases hFirst : i = 0
    · subst i
      exact hasLift_firstOuterHorn_of_invStruct q n sq' (hInv (firstOuterHornInitialEdge n))
    by_cases hLast : i = Fin.last (0 + n + 2)
    · subst i
      exact hasLift_lastOuterHorn_of_invStruct q n sq' (hInv (lastOuterHornFinalEdge n))
    exact (mem_innerFibrations q _ (innerHornInclusions.intro i
      (Fin.pos_iff_ne_zero.mpr hFirst) (Fin.lt_last_iff_ne_last.mpr hLast))).sq_hasLift sq'
  obtain ⟨l⟩ := hLift.exists_lift
  exact hasLift_coreMap_of_simplex sq l.l l.fac_left l.fac_right
    (mem_equivalenceCore_of_horn l.l a l.fac_left)

private theorem orientedCoherentIsoEdge (i : Fin 2) :
    ∃ (e : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u}) (orient : coherentIso.{u} ⟶ coherentIso.{u}),
      e ≫ orient = SSet.yonedaEquiv.symm coherentIso.hom.edge ∧
      stdSimplex.δ i.rev ≫ e = coherentIso.sourceInclusion ∧
      Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct := by
  let forward : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := yonedaEquiv.symm coherentIso.hom.edge
  fin_cases i
  · refine ⟨forward, 𝟙 _, Category.comp_id _, ?_, ?_⟩
    · change stdSimplex.δ (1 : Fin 2) ≫ forward = coherentIso.sourceInclusion
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq]
      rw [coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_symm_zero]
    · exact ⟨coherentIso.invStructHom.ofEq ((Equiv.apply_symm_apply _ _).symm)⟩
  · let back : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := yonedaEquiv.symm coherentIso.inv.edge
    let swap := nerveMap (WalkingIso.fromIso WalkingIso.iso.symm)
    refine ⟨back, swap, ?_, ?_, ?_⟩
    · rw [yonedaEquiv_symm_comp]
      change SSet.yonedaEquiv.symm
        ((nerveMap _).app _ (ComposableArrows.mk₁ WalkingIso.iso.inv)) = forward
      rw [nerveMap_app_mk₁, WalkingIso.fromIso_inv]
      rfl
    · change stdSimplex.δ (0 : Fin 2) ≫ back = coherentIso.sourceInclusion
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.inv.tgt_eq]
      rw [coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_symm_zero]
    · exact ⟨coherentIso.invStructHom.invStructInv.ofEq ((Equiv.apply_symm_apply _ _).symm)⟩

private theorem hasLift_coreMap_oneHorn {X Y : SSet.{u}} [Y.Quasicategory]
    (q : X ⟶ Y) (hq : HasLiftingProperty coherentIso.sourceInclusion q) (i : Fin 2)
    {a : (Λ[1, i] : SSet.{u}) ⟶ (equivalenceCore X : SSet.{u})}
    {b : (Δ[1] : SSet.{u}) ⟶ (equivalenceCore Y : SSet.{u})}
    (sq : CommSq a (horn 1 i).ι (equivalenceCoreMap q) b) : sq.HasLift := by
  let b' := b ≫ (equivalenceCore Y).ι
  have hb : Nonempty (Edge.mk' (yonedaEquiv b')).InvStruct := by
    rw [yonedaEquiv_comp]
    exact edge_mem_equivalenceCore_iff.mp (yonedaEquiv b).2
  obtain ⟨g, hg⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension b').mp hb
  obtain ⟨e, orient, hForward, hVertex, ⟨inv⟩⟩ := orientedCoherentIsoEdge.{u} i
  have hrev : i.rev ≠ i := by fin_cases i <;> decide
  let face := horn.ι i i.rev hrev
  have hg' : e ≫ (orient ≫ g) = b' := by rw [← Category.assoc, hForward, hg]
  let sq' := ambientSquare_of_coreMap sq
  have sqIso : CommSq (face ≫ a ≫ (equivalenceCore X).ι) coherentIso.sourceInclusion q
      (orient ≫ g) := ⟨by
    calc
      _ = face ≫ ((horn 1 i).ι ≫ b') := by rw [Category.assoc, sq'.w]
      _ = stdSimplex.δ i.rev ≫ b' := by rw [← Category.assoc, horn.ι_ι]
      _ = _ := by rw [← hg', ← Category.assoc, hVertex]⟩
  obtain ⟨l⟩ := (hq.sq_hasLift sqIso).exists_lift
  refine hasLift_coreMap_of_simplex sq (e ≫ l.l) ?_ ?_ ?_
  · apply horn.hom_ext'
    intro j hj
    have hj' : j = i.rev := by
      revert j
      fin_cases i <;> decide
    subst j
    rw [horn.ι_ι_assoc, ← Category.assoc, hVertex]
    exact l.fac_left
  · rw [Category.assoc, l.fac_right, hg']
  · rw [yonedaEquiv_comp]
    exact edge_mem_equivalenceCore_iff.mpr ⟨(inv.map l.l).ofEq rfl⟩

/-- An isofibration with quasicategory base induces an ordinary Kan fibration on the
simplicial subcomplexes spanned by equivalences. -/
theorem fibration_equivalenceCoreMap_of_quasicategoryIsofibrations
    {X Y : SSet.{u}} [Y.Quasicategory] (q : X ⟶ Y) (hq : quasicategoryIsofibrations q) :
    Fibration (equivalenceCoreMap q) := by
  obtain ⟨hqInner, hqIso⟩ := (quasicategoryIsofibrations_iff q).mp hq
  let : InnerFibration q := hqInner
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun sq ↦ ?_⟩
  cases n with
  | zero => exact hasLift_coreMap_oneHorn q hqIso i sq
  | succ n => exact hasLift_coreMap_higherHorn q n n (Nat.zero_add n) i sq

-- The forward walking isomorphism lifts from either endpoint over the first projection.
example (i : Fin 2) :
    let Y := coherentIso.{0}
    let P := nerve (Fin 2)
    let X := Y ⨯ P
    let q : X ⟶ Y := prod.fst
    let d : Y ⟶ X := prod.lift (𝟙 Y) (SSet.const (nerveEquiv.symm (0 : Fin 2)))
    let b : (Δ[1] : SSet.{0}) ⟶ (equivalenceCore Y : SSet.{0}) := SSet.yonedaEquiv.symm
      ⟨coherentIso.hom.edge, edge_mem_equivalenceCore_iff.mpr ⟨coherentIso.invStructHom.ofEq rfl⟩⟩
    let a := (horn 1 i).ι ≫ b ≫ equivalenceCoreMap d
    ∃ l : (Δ[1] : SSet.{0}) ⟶ (equivalenceCore X : SSet.{0}),
      (horn 1 i).ι ≫ l = a ∧ l ≫ equivalenceCoreMap q = b := by
  dsimp only
  let Y := coherentIso.{0}
  let P := nerve (Fin 2)
  let X := Y ⨯ P
  let q : X ⟶ Y := prod.fst
  let d : Y ⟶ X := prod.lift (𝟙 Y) (SSet.const (nerveEquiv.symm (0 : Fin 2)))
  let b : (Δ[1] : SSet.{0}) ⟶ (equivalenceCore Y : SSet.{0}) := SSet.yonedaEquiv.symm
    ⟨coherentIso.hom.edge, edge_mem_equivalenceCore_iff.mpr ⟨coherentIso.invStructHom.ofEq rfl⟩⟩
  let a := (horn 1 i).ι ≫ b ≫ equivalenceCoreMap d
  change ∃ l : (Δ[1] : SSet.{0}) ⟶ (equivalenceCore X : SSet.{0}),
    (horn 1 i).ι ≫ l = a ∧ l ≫ equivalenceCoreMap q = b
  have hq : quasicategoryIsofibrations q :=
    quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' Y P).flip
      (quasicategoryIsofibrations_terminal_from P)
  have hSection : equivalenceCoreMap d ≫ equivalenceCoreMap q = 𝟙 _ := by
    change equivalenceCoreFunctor.map d ≫ equivalenceCoreFunctor.map q = 𝟙 _
    rw [← Functor.map_comp, show d ≫ q = 𝟙 Y by simp [d, q]]
    exact equivalenceCoreFunctor.map_id Y
  let sq : CommSq a (horn 1 i).ι (equivalenceCoreMap q) b := ⟨by
    simp only [a, Category.assoc, hSection, Category.comp_id]⟩
  let : Fibration (equivalenceCoreMap q) := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations q hq
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end LeanFormalizations.Quasicategories
