module

public import LeanFormalizations.Quasicategories.FirstOuterHornFilling
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

import LeanFormalizations.Quasicategories.FibrationDuality
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Last outer horns with an invertible final edge

Ordinal reversal takes the last outer horn to the first and sends its final
edge to the initial edge. It reverses the backward edge and exchanges the
two inverse triangles. First outer horn filling therefore gives the other
half of Riehl–Verity Proposition D.4.6 in dimensions at least two. The same
reversal lifts the horn over a prescribed base simplex along an inner fibration.

The inverse-triangle reversal and relative lifting argument follow Brendan Murphy's
[Apache-2.0 atoms-formal development](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/Op.lean)
at commit `e37fd87c8cbf74b8447e5bdc11080afe75447019`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- Inverse data in a simplicial set become inverse data for the reversed edge in its opposite. -/
theorem nonempty_invStruct_op {X : SSet.{u}} (e : X _⦋1⦌)
    (h : Nonempty (Edge.mk' e).InvStruct) :
    Nonempty (Edge.mk' (opObjEquiv.symm e : X.op _⦋1⦌)).InvStruct := by
  obtain ⟨inv⟩ := h
  refine ⟨{ inv := Edge.mk (opObjEquiv.symm inv.inv.edge) ?_ ?_
            homInvId := Edge.CompStruct.mk (opObjEquiv.symm inv.invHomId.simplex) ?_ ?_ ?_
            invHomId := Edge.CompStruct.mk (opObjEquiv.symm inv.homInvId.simplex) ?_ ?_ ?_ }⟩
  all_goals
    have rev₁ : (1 : Fin 2).rev = 0 := rfl
    have rev₀ : (0 : Fin 2).rev = 1 := rfl
    have rev₂₀ : (0 : Fin 3).rev = 2 := rfl
    have rev₂₁ : (1 : Fin 3).rev = 1 := rfl
    have rev₂₂ : (2 : Fin 3).rev = 0 := rfl
    have rev₀₀ : (0 : Fin 1).rev = 0 := rfl
    simp only [op_δ, op_σ, Edge.mk'_edge, Edge.mk_edge, Edge.id_edge, Equiv.apply_symm_apply,
      rev₁, rev₀, rev₂₀, rev₂₁, rev₂₂, rev₀₀, Edge.src_eq, Edge.tgt_eq,
      Edge.CompStruct.d₀, Edge.CompStruct.d₁, Edge.CompStruct.d₂]

private theorem finalEdge_card (n : ℕ) :
    ({Fin.last (0 + n + 2), (Fin.last (0 + n + 1)).castSucc, Fin.last (0 + n + 2)} :
      Finset (Fin (0 + n + 3))).card ≤ 0 + n + 2 := by
  rw [Finset.insert_comm, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
  exact le_trans Finset.card_le_two (by omega)

/-- The edge from the penultimate vertex to the last vertex in the last outer horn. -/
def lastOuterHornFinalEdge (n : ℕ) :
    (Δ[1] : SSet.{u}) ⟶ (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) :=
  SSet.yonedaEquiv.symm
    (horn.edge (0 + n + 2) (Fin.last (0 + n + 2)) (Fin.last (0 + n + 1)).castSucc
      (Fin.last (0 + n + 2)) (Fin.le_last _) (finalEdge_card n))

/-- Including the last horn sends its final edge to the standard edge between the final vertices. -/
theorem lastOuterHornFinalEdge_comp_inclusion (n : ℕ) :
    lastOuterHornFinalEdge.{u} n ≫ (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι =
      stdSimplex.map (SimplexCategory.mkOfLe (Fin.last (0 + n + 1)).castSucc
        (Fin.last (0 + n + 2)) (Fin.le_last _)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, lastOuterHornFinalEdge, Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

/-- In dimension two, the marked final edge is the retained face opposite vertex zero. -/
theorem lastOuterHornFinalEdge_zero_eq : lastOuterHornFinalEdge.{u} 0 = horn₂₂.ι₁₂ := by
  apply (cancel_mono (horn 2 (2 : Fin 3)).ι).1
  refine (lastOuterHornFinalEdge_comp_inclusion 0).trans ?_
  rw [horn.ι_ι]
  apply congrArg stdSimplex.map
  ext i : 3
  fin_cases i <;> decide

private theorem yonedaEquiv_opEdgeMap {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map f) =
      SSet.opObjEquiv.symm (SSet.yonedaEquiv f) := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
  rw [SSet.yonedaEquiv_comp, SSet.opFunctor_map, Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_app]
  have h : SSet.opObjEquiv.{u} (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [h, Equiv.apply_symm_apply, op_id]
  simp

private theorem reverse_initialStandardEdge (n : ℕ) :
    (stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (0 + n + 3)) 1 (Fin.zero_le _)) :
      (Δ[1] : SSet.{u}) ⟶ Δ[0 + n + 2]) ≫ (stdSimplex.opIso ⦋0 + n + 2⦌).inv =
    (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.map
      (SimplexCategory.mkOfLe (Fin.last (0 + n + 1)).castSucc (Fin.last (0 + n + 2)) (Fin.le_last _))) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map, SSet.yonedaEquiv_comp]
  apply SSet.opObjEquiv.injective
  apply stdSimplex.ext
  intro k
  fin_cases k <;> rfl

private theorem opHornIso_at_reversedIndex (n : ℕ) (i j : Fin (n + 1)) (h : i.rev = j) :
    ∃ e : Arrow.mk (SSet.opFunctor.{u}.map (horn n i).ι) ≅ Arrow.mk (horn n j).ι,
      e.inv.right = (stdSimplex.opIso ⦋n⦌).inv := by
  subst j
  exact ⟨opHornIso n i, opHornIso_inv_right n i⟩

/-- Opposite horn reversal exchanges the actual initial and final edges. -/
theorem firstOuterHornInitialEdge_opHornIso_inv_left (n : ℕ)
    (i : Arrow.mk (SSet.opFunctor.map (horn.{u} (0 + n + 2) (Fin.last (0 + n + 2))).ι) ≅
      Arrow.mk (horn.{u} (0 + n + 2) 0).ι)
    (hi : i.inv.right = (stdSimplex.opIso ⦋0 + n + 2⦌).inv) :
    firstOuterHornInitialEdge n ≫ i.inv.left =
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (lastOuterHornFinalEdge n) := by
  let j := (horn.{u} (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let k := (horn.{u} (0 + n + 2) 0).ι
  have : Mono j := by
    dsimp only [j]
    infer_instance
  have : Mono (SSet.opFunctor.map j) :=
    inferInstanceAs (Mono (SSet.opEquivalence.functor.map j))
  apply (cancel_mono (SSet.opFunctor.map j)).1
  have hSquare : k ≫ i.inv.right = i.inv.left ≫ SSet.opFunctor.map j := (Arrow.w i.inv).symm
  calc
    _ = (firstOuterHornInitialEdge n ≫ k) ≫ i.inv.right := by
      exact (Category.assoc _ _ _).trans
        ((congrArg (firstOuterHornInitialEdge n ≫ ·) hSquare.symm).trans
          (Category.assoc _ _ _).symm)
    _ = _ := by
      dsimp only [j, k]
      rw [hi, firstOuterHornInitialEdge_ι, reverse_initialStandardEdge, Category.assoc,
        ← Functor.map_comp, lastOuterHornFinalEdge_comp_inclusion]

private theorem hasLift_of_reindexed_op_iff {A B C D X Y : SSet.{u}}
    {j : A ⟶ B} {k : C ⟶ D} {p : X ⟶ Y} {d : A ⟶ X} {c : B ⟶ Y}
    (i : Arrow.mk (SSet.opFunctor.map j) ≅ Arrow.mk k)
    (sq : CommSq d j p c)
    (sq' : CommSq (i.inv.left ≫ SSet.opFunctor.map d) k (SSet.opFunctor.map p)
      (i.inv.right ≫ SSet.opFunctor.map c)) : sq'.HasLift ↔ sq.HasLift := by
  have hMapSq : i.inv.left ≫ SSet.opFunctor.map j = k ≫ i.inv.right := Arrow.w i.inv
  have hSq : SSet.opFunctor.map j ≫ i.hom.right = i.hom.left ≫ k := (Arrow.w i.hom).symm
  let ff : SSet.opFunctor.{u}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  constructor
  · intro h
    obtain ⟨lift⟩ := h.exists_lift
    refine CommSq.HasLift.mk' ⟨ff.preimage (i.hom.right ≫ lift.l),
      ff.map_injective ?_, ff.map_injective ?_⟩
    · rw [Functor.map_comp, Functor.FullyFaithful.map_preimage, ← Category.assoc, hSq,
        Category.assoc, lift.fac_left]
      exact Arrow.hom_inv_id_left_assoc i _
    · rw [Functor.map_comp, Functor.FullyFaithful.map_preimage, Category.assoc, lift.fac_right]
      exact Arrow.hom_inv_id_right_assoc i _
  · intro h
    obtain ⟨lift⟩ := h.exists_lift
    refine CommSq.HasLift.mk' ⟨i.inv.right ≫ SSet.opFunctor.map lift.l, ?_, ?_⟩
    · rw [← Category.assoc, ← hMapSq, Category.assoc, ← Functor.map_comp, lift.fac_left]
    · rw [Category.assoc, ← Functor.map_comp, lift.fac_right]


private theorem initialEdge_invStruct_of_op {X : SSet.{u}} (n : ℕ)
    (e : Arrow.mk (SSet.opFunctor.map (horn.{u} (0 + n + 2) (Fin.last (0 + n + 2))).ι) ≅
      Arrow.mk (horn.{u} (0 + n + 2) 0).ι)
    (he : e.inv.right = (stdSimplex.opIso ⦋0 + n + 2⦌).inv)
    (f : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ X)
    (hf : Nonempty (Edge.mk' (SSet.yonedaEquiv (lastOuterHornFinalEdge n ≫ f))).InvStruct) :
    Nonempty (Edge.mk' (SSet.yonedaEquiv
      (firstOuterHornInitialEdge n ≫ (e.inv.left ≫ SSet.opFunctor.map f)))).InvStruct := by
  have hEdge := firstOuterHornInitialEdge_opHornIso_inv_left n e he
  have hImage : SSet.yonedaEquiv
      (firstOuterHornInitialEdge n ≫ (e.inv.left ≫ SSet.opFunctor.map f)) =
      SSet.opObjEquiv.symm (SSet.yonedaEquiv (lastOuterHornFinalEdge n ≫ f)) := by
    rw [← Category.assoc, hEdge, Category.assoc, ← Functor.map_comp, yonedaEquiv_opEdgeMap]
  exact hImage ▸ nonempty_invStruct_op _ hf

/-- A last outer horn of dimension at least two extends if its final edge has an inverse
with both inverse triangles (Riehl–Verity, Proposition D.4.6, last outer horn case). -/
theorem exists_lastOuterHornExtension_of_invStruct
    {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (f : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ X)
    (hf : Nonempty (Edge.mk' (SSet.yonedaEquiv (lastOuterHornFinalEdge n ≫ f))).InvStruct) :
    ∃ g : (Δ[0 + n + 2] : SSet.{u}) ⟶ X, (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫ g = f := by
  let j := (horn.{u} (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let k := (horn.{u} (0 + n + 2) 0).ι
  obtain ⟨e, he⟩ := opHornIso_at_reversedIndex (0 + n + 2) _ _ (Fin.rev_last _)
  let f' : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X.op := e.inv.left ≫ SSet.opFunctor.map f
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨g, hg⟩ := exists_firstOuterHornExtension_of_invStruct n f'
    (initialEdge_invStruct_of_op n e he f hf)
  let full : SSet.opFunctor.{u}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  refine ⟨full.preimage (e.hom.right ≫ g), full.map_injective ?_⟩
  change SSet.opFunctor.map (j ≫ full.preimage (e.hom.right ≫ g)) = SSet.opFunctor.map f
  have hSquare : SSet.opFunctor.map j ≫ e.hom.right = e.hom.left ≫ k := (Arrow.w e.hom).symm
  have hg' : k ≫ g = f' := hg
  rw [Functor.map_comp, Functor.FullyFaithful.map_preimage, ← Category.assoc, hSquare,
    Category.assoc, hg']
  exact Arrow.hom_inv_id_left_assoc e _

/-- A last outer horn with an invertible final edge lifts over any prescribed simplex
along an inner fibration with quasicategory base. -/
theorem hasLift_lastOuterHorn_of_invStruct
    {X Y : SSet.{u}} [Y.Quasicategory] (q : X ⟶ Y) [InnerFibration q] (n : ℕ)
    {f : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ X}
    {g : (Δ[0 + n + 2] : SSet.{u}) ⟶ Y}
    (sq : CommSq f (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι q g)
    (hf : Nonempty (Edge.mk' (SSet.yonedaEquiv (lastOuterHornFinalEdge n ≫ f))).InvStruct) :
    sq.HasLift := by
  let j := (horn.{u} (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let k := (horn.{u} (0 + n + 2) 0).ι
  obtain ⟨e, he⟩ := opHornIso_at_reversedIndex (0 + n + 2) _ _ (Fin.rev_last _)
  let f' : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X.op := e.inv.left ≫ SSet.opFunctor.map f
  let g' : (Δ[0 + n + 2] : SSet.{u}) ⟶ Y.op := e.inv.right ≫ SSet.opFunctor.map g
  let : Y.op.Quasicategory := quasicategory_op
  let : InnerFibration (SSet.opFunctor.map q) := (innerFibration_iff _).2
    ((innerFibrations_iff_op_innerFibrations q).1 (mem_innerFibrations q))
  have hInvSquare : e.inv.left ≫ SSet.opFunctor.map j = k ≫ e.inv.right := Arrow.w e.inv
  have hSq : f ≫ q = j ≫ g := sq.w
  have sq' : CommSq f' k (SSet.opFunctor.map q) g' := ⟨by
    dsimp only [f', g']
    rw [Category.assoc, ← Functor.map_comp, hSq, Functor.map_comp, ← Category.assoc,
      hInvSquare, Category.assoc]⟩
  exact (hasLift_of_reindexed_op_iff e sq sq').1
    (hasLift_firstOuterHorn_of_invStruct (SSet.opFunctor.map q) n sq'
      (initialEdge_invStruct_of_op n e he f hf))

private theorem finalEdge_coherentIso_invHomId :
    SSet.yonedaEquiv ((lastOuterHornFinalEdge.{u} 0 ≫ (horn 2 (Fin.last 2)).ι) ≫
      SSet.yonedaEquiv.symm coherentIso.invHomId.simplex) = coherentIso.hom.edge := by
  have hδ : SimplexCategory.mkOfLe (Fin.last 1).castSucc (Fin.last 2) (Fin.le_last _) =
      SimplexCategory.δ (0 : Fin 3) := by
    ext i : 3
    fin_cases i <;> rfl
  rw [lastOuterHornFinalEdge_comp_inclusion, hδ, SSet.yonedaEquiv_symm_naturality_left,
    Equiv.apply_symm_apply]
  exact coherentIso.invHomId.d₀

-- The final edge is the nonidentity arrow in the walking isomorphism.
example : ∃ f : (Λ[2, Fin.last 2] : SSet.{u}) ⟶ coherentIso.{u},
    SSet.yonedaEquiv (lastOuterHornFinalEdge 0 ≫ f) = coherentIso.hom.edge ∧
      ∃ g : (Δ[2] : SSet.{u}) ⟶ coherentIso.{u}, (horn 2 (Fin.last 2)).ι ≫ g = f := by
  let f := (horn.{u} 2 (Fin.last 2)).ι ≫ SSet.yonedaEquiv.symm coherentIso.invHomId.simplex
  have hedge : SSet.yonedaEquiv (lastOuterHornFinalEdge 0 ≫ f) = coherentIso.hom.edge := by
    dsimp only [f]
    rw [← Category.assoc, finalEdge_coherentIso_invHomId]
  exact ⟨f, hedge, exists_lastOuterHornExtension_of_invStruct 0 f
    ⟨coherentIso.invStructHom.ofEq hedge.symm⟩⟩

-- The last horn of an invertible triangle lifts over a nonconstant simplex of the walking isomorphism.
example :
    let g : (Δ[2] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.invHomId.simplex
    let f := (horn 2 (Fin.last 2)).ι ≫ g ≫ prod.lift (𝟙 coherentIso.{u}) (𝟙 coherentIso.{u})
    ∃ l : (Δ[2] : SSet.{u}) ⟶ coherentIso.{u} ⨯ coherentIso.{u},
      (horn 2 (Fin.last 2)).ι ≫ l = f ∧ l ≫ prod.fst = g := by
  let X := coherentIso.{u} ⨯ coherentIso.{u}
  let d : coherentIso.{u} ⟶ X := prod.lift (𝟙 _) (𝟙 _)
  let q : X ⟶ coherentIso.{u} := prod.fst
  let g : (Δ[2] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.invHomId.simplex
  let f := (horn 2 (Fin.last 2)).ι ≫ g ≫ d
  change ∃ l : (Δ[2] : SSet.{u}) ⟶ X, (horn 2 (Fin.last 2)).ι ≫ l = f ∧ l ≫ q = g
  let : InnerFibration q := (innerFibration_iff q).2
    (innerFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' coherentIso.{u} coherentIso.{u}).flip
      ((innerFibration_iff (terminal.from coherentIso.{u})).1 inferInstance))
  let sq : CommSq f (horn 2 (Fin.last 2)).ι q g := ⟨by simp [f, d, q]⟩
  have hEdge : (coherentIso.hom.map d).edge = SSet.yonedaEquiv (lastOuterHornFinalEdge 0 ≫ f) := by
    change d.app _ coherentIso.hom.edge = _
    dsimp only [f, g]
    rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, finalEdge_coherentIso_invHomId]
  obtain ⟨l⟩ := (hasLift_lastOuterHorn_of_invStruct q 0 sq
    ⟨(coherentIso.invStructHom.map d).ofEq hEdge⟩).exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩

private theorem opEdgeMap_injective {X : SSet.{u}} :
    Function.Injective (fun e : (Δ[1] : SSet.{u}) ⟶ X ↦
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e) := fun _ _ h ↦
  SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    ((cancel_epi (stdSimplex.opIso ⦋1⦌).inv).1 h)

/-- Opposite preserves the prescribed base and marked edge of the outer lifting square. -/
theorem op_firstOuterHorn_iff_hasLift_lastOuterHorn {X Y : SSet.{u}}
    (p : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    (∀ (n : ℕ) {d : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X.op} {c : Δ[0 + n + 2] ⟶ Y.op}
      (sq : CommSq d (horn (0 + n + 2) 0).ι (SSet.opFunctor.map p) c),
      firstOuterHornInitialEdge n ≫ d = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e →
      sq.HasLift) ↔
    (∀ (n : ℕ) {d : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ X}
      {c : Δ[0 + n + 2] ⟶ Y} (sq : CommSq d (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p c),
      lastOuterHornFinalEdge n ≫ d = e → sq.HasLift) := by
  let ff : SSet.opFunctor.{u}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  constructor
  · intro h n d c sq hd
    obtain ⟨i, hi⟩ := opHornIso_at_reversedIndex (0 + n + 2) _ _ (Fin.rev_last _)
    let j := (horn.{u} (0 + n + 2) (Fin.last (0 + n + 2))).ι
    let k := (horn.{u} (0 + n + 2) 0).ι
    have hw : i.inv.left ≫ SSet.opFunctor.map j = k ≫ i.inv.right := Arrow.w i.inv
    have sq' : CommSq (i.inv.left ≫ SSet.opFunctor.map d) (horn (0 + n + 2) 0).ι
        (SSet.opFunctor.map p) (i.inv.right ≫ SSet.opFunctor.map c) := ⟨by
      rw [Category.assoc, ← Functor.map_comp, sq.w, Functor.map_comp, ← Category.assoc,
        hw, Category.assoc]⟩
    apply (hasLift_of_reindexed_op_iff i sq sq').mp
    apply h n sq'
    rw [← Category.assoc, firstOuterHornInitialEdge_opHornIso_inv_left n i hi,
      Category.assoc, ← Functor.map_comp, hd]
  · intro h n d c sq hd
    obtain ⟨i, hi⟩ := opHornIso_at_reversedIndex (0 + n + 2) _ _ (Fin.rev_last _)
    let j := (horn.{u} (0 + n + 2) (Fin.last (0 + n + 2))).ι
    let k := (horn.{u} (0 + n + 2) 0).ι
    let d₀ := ff.preimage (i.hom.left ≫ d)
    let c₀ := ff.preimage (i.hom.right ≫ c)
    have hd₀ : SSet.opFunctor.map d₀ = i.hom.left ≫ d := ff.map_preimage _
    have hc₀ : SSet.opFunctor.map c₀ = i.hom.right ≫ c := ff.map_preimage _
    have hd' : i.inv.left ≫ SSet.opFunctor.map d₀ = d := by
      rw [hd₀, Arrow.inv_hom_id_left_assoc]
    have hc' : i.inv.right ≫ SSet.opFunctor.map c₀ = c := by
      rw [hc₀, Arrow.inv_hom_id_right_assoc]
    have hw : i.hom.left ≫ k = SSet.opFunctor.map j ≫ i.hom.right := Arrow.w i.hom
    have sq₀ : CommSq d₀ (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p c₀ := ⟨by
      apply ff.map_injective
      rw [Functor.map_comp, Functor.map_comp, hd₀, hc₀, Category.assoc, sq.w,
        ← Category.assoc, hw, Category.assoc]⟩
    have sq' : CommSq (i.inv.left ≫ SSet.opFunctor.map d₀) (horn (0 + n + 2) 0).ι
        (SSet.opFunctor.map p) (i.inv.right ≫ SSet.opFunctor.map c₀) := hd' ▸ hc' ▸ sq
    have hm : lastOuterHornFinalEdge n ≫ d₀ = e := by
      apply opEdgeMap_injective
      dsimp only
      rw [Functor.map_comp, ← Category.assoc, ← firstOuterHornInitialEdge_opHornIso_inv_left n i hi,
        Category.assoc, hd', hd]
    have hl := (hasLift_of_reindexed_op_iff i sq₀ sq').mpr (h n sq₀ hm)
    simpa only [hd', hc'] using hl

end LeanFormalizations.Quasicategories
