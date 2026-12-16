module

public import LeanFormalizations.Quasicategories.FirstOuterHornFilling
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Relative first outer horn prisms

The regular pairing on the union of a first outer horn times a simplex and
a simplex times a boundary attaches inner horns and first outer horns.
The first outer attachments use the original corner edge from `(0, 0)` to
`(1, 0)`. When the boundary is positive-dimensional this edge already lies
in the boundary arm. A lifting hypothesis on that fixed edge therefore
applies throughout the attachment of cells over the prescribed base map.

The proof supplies the geometric prism step for the coherent-source lifting
problem of Riehl–Verity D.5.2. It adapts Brendan Murphy's Apache-2.0 Atoms
`FunctionSpace.lean` at `e37fd87c8cbf74b8447e5bdc11080afe75447019`.
[Transfinite lifting](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/FunctionSpace.lean#L16-L41) ·
[Relative pairing and prisms](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/FunctionSpace.lean#L160-L275)
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

universe w v u

namespace LeanFormalizations.Quasicategories

open SSet

open HasLiftingProperty.transfiniteComposition in
private theorem hasLift_of_stage_lifts {C : Type u} [Category.{v} C] {J : Type w}
    [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J] {F : J ⥤ C}
    [F.IsWellOrderContinuous] {c : Cocone F} (hc : IsColimit c) {X Y : C} {p : X ⟶ Y}
    {a : F.obj ⊥ ⟶ X} {b : c.pt ⟶ Y}
    (h : ∀ (j : J) (_ : ¬ IsMax j) (s : SqStruct c p a b j), s.sq.HasLift)
    (sq : CommSq a (c.ι.app ⊥) p b) : sq.HasLift := by
  let d : (sqFunctor c p a b).WellOrderInductionData := .ofExists
    (fun j hj s ↦ by
      obtain ⟨l⟩ := (h j hj s).exists_lift
      refine ⟨{ f' := l.l, w₁ := ?_, w₂ := l.fac_right }, SqStruct.ext l.fac_left⟩
      exact (congrArg (· ≫ l.l) (F.map_comp (homOfLE bot_le) (homOfLE (Order.le_succ j)))).trans
        ((Category.assoc _ _ _).trans ((congrArg _ l.fac_left).trans s.w₁)))
    (fun j hj s ↦ ⟨wellOrderInductionData.lift hj s, fun i hij ↦
      wellOrderInductionData.map_lift hj s hij⟩)
  obtain ⟨s, hs⟩ := d.surjective { w₂ := sq.w, .. }
  have hBottom := congrArg SqStruct.f' hs
  let t : Cocone F := Cocone.mk X
    { app j := (s.1 ⟨j⟩).f'
      naturality _ _ f := (congrArg SqStruct.f' (s.2 f.op)).trans (Category.comp_id _).symm }
  refine ⟨⟨⟨hc.desc t, ?_, hc.hom_ext fun j ↦ ?_⟩⟩⟩
  · rw [hc.fac t ⊥]
    exact hBottom
  · rw [reassoc_of% (hc.fac t j)]
    exact (s.1 ⟨j⟩).w₂

/-- A lifting problem against a regular pairing can be solved cellwise.
Each cell receives the restriction of the prescribed map on their intersection. -/
theorem hasLift_of_regularPairing {Z : SSet.{u}} {A : Z.Subcomplex} (P : A.Pairing)
    [P.IsRegular] {X Y : SSet.{u}} {q : X ⟶ Y} {a : (A : SSet.{u}) ⟶ X} {b : Z ⟶ Y}
    (sq : CommSq a A.ι q b)
    (h : ∀ (x : P.II)
      (f : (horn (x.1.dim + 1) ((P.isUniquelyCodimOneFace x).index rfl) : SSet.{u}) ⟶ X)
      (cellSq : CommSq f (horn (x.1.dim + 1) ((P.isUniquelyCodimOneFace x).index rfl)).ι q
        (SSet.yonedaEquiv.symm ((P.p x).val.cast (P.isUniquelyCodimOneFace x).dim_eq).simplex ≫ b)),
      (∀ (k : ℕ) (y : (horn (x.1.dim + 1) ((P.isUniquelyCodimOneFace x).index rfl) : SSet.{u}) _⦋k⦌)
        (hy : (SSet.yonedaEquiv.symm ((P.p x).val.cast (P.isUniquelyCodimOneFace x).dim_eq).simplex).app
          _ y.1 ∈ A.obj _), f.app _ y = a.app _ ⟨_, hy⟩) → cellSq.HasLift) : sq.HasLift := by
  let K := P.rankFunction.relativeCellComplex
  have hBot : K.isoBot.hom ≫ A.ι = K.incl.app ⊥ := ((Iso.inv_comp_eq _).1 K.fac).symm
  have sqBot : CommSq (K.isoBot.hom ≫ a) (K.incl.app ⊥) q b :=
    ⟨by rw [Category.assoc, sq.w, ← Category.assoc, hBot]⟩
  have hStage (j : ℕ) (_ : ¬ IsMax j) (s : HasLiftingProperty.transfiniteComposition.SqStruct
      (Cocone.mk Z K.incl) q (K.isoBot.hom ≫ a) b j) : s.sq.HasLift := by
    let f := P.rankFunction
    have hCell (c : f.Cell j) :
        (⟨(Category.assoc _ _ _).trans ((congrArg (c.mapHorn ≫ ·) s.w₂).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) c.mapHorn_ι).trans
            (Category.assoc _ _ _))))⟩ :
          CommSq (c.mapHorn ≫ s.f') c.horn.ι q (c.map ≫ b)).HasLift := by
      refine h c.s _ _ fun k y hy ↦ ?_
      have compat := congrArg (fun g ↦ g.app _ (K.isoBot.inv.app (op ⦋k⦌) ⟨_, hy⟩)) s.w₁
      exact compat
    let l (c : f.Cell j) := (hCell c).exists_lift.some
    have hGlue : f.t j ≫ s.f' = f.m j ≫ Sigma.desc fun c ↦ (l c).l :=
      Sigma.hom_ext _ _ fun c ↦ (c.ι_t_assoc s.f').trans (((l c).fac_left).symm.trans
        ((congrArg (c.horn.ι ≫ ·) (Sigma.ι_comp_desc (fun c ↦ (l c).l) c).symm).trans
          (Subcomplex.Pairing.RankFunction.Cell.ι_m_assoc f c _).symm))
    refine ⟨⟨⟨(f.isPushout j).desc s.f' _ hGlue, (f.isPushout j).inl_desc _ _ _, ?_⟩⟩⟩
    apply (f.isPushout j).hom_ext
    · exact ((f.isPushout j).inl_desc_assoc _ _ _ _).trans s.w₂
    · refine ((f.isPushout j).inr_desc_assoc _ _ _ _).trans (Sigma.hom_ext _ _ fun c ↦ ?_)
      exact (Sigma.ι_comp_desc_assoc _ _ _).trans ((l c).fac_right.trans
        ((c.ι_b_assoc _).trans (c.mapToSucc_ι_assoc b)).symm)
  obtain ⟨l⟩ := (hasLift_of_stage_lifts K.isColimit hStage sqBot).exists_lift
  refine ⟨⟨⟨l.l, ?_, l.fac_right⟩⟩⟩
  calc
    A.ι ≫ l.l = (K.isoBot.inv ≫ K.incl.app ⊥) ≫ l.l := by rw [K.fac]
    _ = a := by rw [Category.assoc, l.fac_left, Iso.inv_hom_id_assoc]

private theorem edge_mem_positiveBoundary_of_vertices_eq {n : ℕ} (s : (Δ[n + 1] : SSet.{u}) _⦋1⦌)
    (h : s 0 = s 1) : s ∈ (boundary (n + 1)).obj (op ⦋1⦌) := by
  intro hs
  have hVertex (i : Fin 2) : s i = s 0 := by fin_cases i <;> first | rfl | exact h.symm
  obtain ⟨i, hi⟩ := hs 0
  obtain ⟨j, hj⟩ := hs (Fin.last _)
  exact Fin.last_pos.ne ((hi.symm.trans (hVertex i)).trans ((hVertex j).symm.trans hj))

/-- The edge `(0,0) → (1,0)` in the boundary arm of the first outer horn prism. -/
def firstOuterHornPrismCorner (m n : ℕ) :
    ((horn (m + 1) 0).unionProd (boundary (n + 1)) : SSet.{u}) _⦋1⦌ := by
  let x := stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe (0 : Fin (m + 2)) 1 (Fin.zero_le _))
  let y := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋n + 1⦌ 0)
  refine ⟨(x, y), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)⟩
  exact edge_mem_positiveBoundary_of_vertices_eq y rfl

/-- In the ambient product the corner is the initial edge paired with the constant edge at zero. -/
theorem firstOuterHornPrismCorner_val (m n : ℕ) :
    (firstOuterHornPrismCorner.{u} m n).1 =
      (stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe (0 : Fin (m + 2)) 1 (Fin.zero_le _)),
        stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋n + 1⦌ 0)) := by
  unfold firstOuterHornPrismCorner
  rfl

private theorem firstOuterHornPrismCorner_eq (m n : ℕ)
    (z : ((horn (m + 1) 0).unionProd (boundary (n + 1)) : SSet.{u}) _⦋1⦌)
    (hx₀ : z.1.1 0 = 0) (hx₁ : z.1.1 1 = 1) (hy₀ : z.1.2 0 = 0) (hy₁ : z.1.2 1 = 0) :
    z = firstOuterHornPrismCorner m n := by
  apply Subtype.ext
  apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i
  · exact hx₀
  · exact hx₁
  · exact hy₀
  · exact hy₁

private theorem yonedaEquiv_firstOuterHornInitialEdge (n : ℕ) :
    SSet.yonedaEquiv (firstOuterHornInitialEdge.{u} n) =
      horn.edge (0 + n + 2) 0 0 1 (Fin.zero_le _) (by simp) := by
  apply Subtype.ext
  change (horn (0 + n + 2) 0).ι.app _ (SSet.yonedaEquiv (firstOuterHornInitialEdge n)) = _
  rw [← SSet.yonedaEquiv_comp, firstOuterHornInitialEdge_ι, SSet.yonedaEquiv_map]
  change _ = stdSimplex.edge (0 + n + 2) 0 1 (Fin.zero_le _)
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

/-- The prism pairing requires only inner lifts and first outer lifts whose
initial edge is the prescribed corner. -/
theorem hasLift_firstOuterHornPrism_of_corner_lifts {X Y : SSet.{u}}
    (q : X ⟶ Y) [InnerFibration q] (m n : ℕ)
    {f : ((horn (m + 1) 0).unionProd (boundary (n + 1)) : SSet.{u}) ⟶ X}
    {g : (Δ[m + 1] : SSet.{u}) ⊗ Δ[n + 1] ⟶ Y}
    (sq : CommSq f ((horn (m + 1) 0).unionProd (boundary (n + 1))).ι q g)
    (liftCorner : ∀ (d : ℕ) {a : (Λ[0 + d + 2, 0] : SSet.{u}) ⟶ X} {b : Δ[0 + d + 2] ⟶ Y}
      (cellSq : CommSq a (horn (0 + d + 2) 0).ι q b),
      firstOuterHornInitialEdge d ≫ a =
        SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) (firstOuterHornPrismCorner m n)) →
      cellSq.HasLift) : sq.HasLift := by
  have liftCell (k d : ℕ) (hk : 0 + d = k)
      {a : (Λ[k + 2, 0] : SSet.{u}) ⟶ X} {b : Δ[k + 2] ⟶ Y}
      (cellSq : CommSq a (horn (k + 2) 0).ι q b)
      (hEdge : a.app (op ⦋1⦌) (horn.edge (k + 2) 0 0 1 (Fin.zero_le _) (by simp)) =
        f.app (op ⦋1⦌) (firstOuterHornPrismCorner m n)) : cellSq.HasLift := by
    subst k
    apply liftCorner d cellSq
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_firstOuterHornInitialEdge, Equiv.apply_symm_apply]
    exact hEdge
  let A := (horn.{u} (m + 1) 0).unionProd (boundary (n + 1))
  let P := prodStdSimplex.pairingCore.{u} (0 : Fin (m + 1)) (n + 1)
  refine hasLift_of_regularPairing P.pairing sq fun x ↦ ?_
  obtain ⟨s, rfl⟩ := P.equivII.surjective x
  have hs : ((P.pairing.p (P.equivII s)).val.cast
      (P.pairing.isUniquelyCodimOneFace (P.equivII s)).dim_eq).simplex =
        (s.x.cast s.hd).simplex := by
    have hCast (y : A.N) (hy : y.dim = s.d + 1) (heq : y = s.x) :
        (y.cast hy).simplex = (s.x.cast s.hd).simplex := by
      subst y
      rfl
    exact hCast _ _ ((P.type₁_pairing s).symm.trans (prodStdSimplex.type₁_pairingCore _ s))
  have hIndex : (P.pairing.isUniquelyCodimOneFace (P.equivII s)).index rfl = P.index s := by
    have index_eq (t : A.N) (ht : t = P.type₁ s)
        (hFace : S.IsUniquelyCodimOneFace (P.type₂ s).toS t.toS) :
        hFace.index rfl = P.index s := by
      subst t
      exact P.isUniquelyCodimOneFace_index s
    exact index_eq _ (P.type₁_pairing s).symm _
  rw [hs, hIndex]
  intro a cellSq hCompat
  obtain ⟨y, d, hd, k, hk⟩ := s
  by_cases h0 : k = 0
  · subst k
    have hy₀ : (y.cast hd).simplex.2 (Fin.castSucc 0) = 0 := by
      obtain ⟨i, hi⟩ := prodStdSimplex.pairingCore.mem_range_right y hd 0
      exact nonpos_iff_eq_zero.1 (hi ▸ stdSimplex.monotone_apply _ (Fin.zero_le i))
    have hy₁ := hk.simplex_snd_succ.trans hy₀
    cases d with
    | zero =>
      exact ((y.cast hd).notMem ((Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inl (edge_mem_positiveBoundary_of_vertices_eq _ (hy₀.trans hy₁.symm))))).elim
    | succ d =>
      let edge := horn.edge (d + 2) 0 0 1 (Fin.zero_le _) (by simp)
      have hMem : (SSet.yonedaEquiv.symm (y.cast hd).simplex).app (op ⦋1⦌) edge.1 ∈ A.obj _ :=
        (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl (edge_mem_positiveBoundary_of_vertices_eq _ (hy₀.trans hy₁.symm)))
      have hCorner : (⟨_, hMem⟩ : (A : SSet.{u}) _⦋1⦌) = firstOuterHornPrismCorner m n :=
        firstOuterHornPrismCorner_eq m n _ hk.simplex_fst_castSucc hk.simplex_fst_succ hy₀ hy₁
      apply liftCell d d (Nat.zero_add d) cellSq
      exact (hCompat 1 edge hMem).trans (congrArg (fun z ↦ f.app (op ⦋1⦌) z) hCorner)
  · have hInner : HasLiftingProperty (horn (d + 1) (Fin.castSucc k)).ι q :=
      mem_innerFibrations q _ (horn_ι_mem_innerHornInclusions
        (Fin.pos_iff_ne_zero.2 (by simpa using h0)) (Fin.castSucc_lt_last k))
    exact hInner.sq_hasLift cellSq

/-- A first outer horn by a positive-dimensional boundary lifts along an inner fibration
over a quasicategory when the given map carries the corner edge to an equivalence. -/
theorem hasLift_firstOuterHornPrism_of_invStruct {X Y : SSet.{u}} [Y.Quasicategory]
    (q : X ⟶ Y) [InnerFibration q] (m n : ℕ)
    {f : ((horn (m + 1) 0).unionProd (boundary (n + 1)) : SSet.{u}) ⟶ X}
    {g : (Δ[m + 1] : SSet.{u}) ⊗ Δ[n + 1] ⟶ Y}
    (sq : CommSq f ((horn (m + 1) 0).unionProd (boundary (n + 1))).ι q g)
    (hf : Nonempty (Edge.mk' (f.app (op ⦋1⦌) (firstOuterHornPrismCorner m n))).InvStruct) :
    sq.HasLift := by
  apply hasLift_firstOuterHornPrism_of_corner_lifts q m n sq
  intro d a b cellSq hEdge
  apply hasLift_firstOuterHorn_of_invStruct q d cellSq
  rw [hEdge, Equiv.apply_symm_apply]
  exact hf

-- A square prism over the walking isomorphism lifts with its nonidentity corner prescribed.
example :
    let A := (horn.{u} 1 0).unionProd (boundary 1)
    let g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ coherentIso.{u} :=
      CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge
    let f := A.ι ≫ g ≫ prod.lift (𝟙 coherentIso.{u}) (𝟙 coherentIso.{u})
    ∃ l : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ coherentIso.{u} ⨯ coherentIso.{u},
      A.ι ≫ l = f ∧ l ≫ prod.fst = g := by
  let A := (horn.{u} 1 0).unionProd (boundary 1)
  let X := coherentIso.{u} ⨯ coherentIso.{u}
  let d : coherentIso.{u} ⟶ X := prod.lift (𝟙 _) (𝟙 _)
  let q : X ⟶ coherentIso.{u} := prod.fst
  let g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ coherentIso.{u} :=
    CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge
  let f := A.ι ≫ g ≫ d
  change ∃ l : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, A.ι ≫ l = f ∧ l ≫ q = g
  let : InnerFibration q := (innerFibration_iff q).2
    (innerFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' coherentIso.{u} coherentIso.{u}).flip
      ((innerFibration_iff (terminal.from coherentIso.{u})).1 inferInstance))
  let sq : CommSq f A.ι q g := ⟨by simp [f, d, q]⟩
  have hBase : g.app (op ⦋1⦌) (firstOuterHornPrismCorner 0 0).1 = coherentIso.hom.edge := by
    change (SSet.yonedaEquiv.symm coherentIso.hom.edge).app _ (firstOuterHornPrismCorner 0 0).1.1 = _
    rw [SSet.yonedaEquiv_symm_app]
    have hId : stdSimplex.objEquiv (firstOuterHornPrismCorner.{u} 0 0).1.1 = 𝟙 ⦋1⦌ := by
      ext i : 3
      fin_cases i <;> rfl
    rw [hId, op_id, coherentIso.map_id]
    rfl
  have hEdge : f.app (op ⦋1⦌) (firstOuterHornPrismCorner 0 0) = (coherentIso.hom.map d).edge := by
    change d.app _ (g.app _ (firstOuterHornPrismCorner 0 0).1) = d.app _ coherentIso.hom.edge
    rw [hBase]
  obtain ⟨l⟩ := (hasLift_firstOuterHornPrism_of_invStruct q 0 0 sq
    ⟨(coherentIso.invStructHom.map d).ofEq hEdge.symm⟩).exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩

end LeanFormalizations.Quasicategories
