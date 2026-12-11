module

public import LeanFormalizations.Quasicategories.TwistedArrowHorn
public import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
public import LeanFormalizations.Quasicategories.InitialObjects

import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.FinalVertexFilteredness
import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import LeanFormalizations.Quasicategories.SimplicialJoinUnit

/-!
# The coherent zero section of the twisted-arrow projection

A single coherent factorization through a zero vertex produces the
basepoint of the mapping-space family. See Lurie, *Higher Algebra*,
Definition 1.1.1.1, Remark 1.1.2.8 and Construction 5.2.1.1.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

open SSet AugmentedSimplexCategory

noncomputable section

private def joinedSimplexMap {n m : ℕ} {K L : SSet.{u}}
    (f : (Δ[n] : SSet.{u}) ⟶ K) (g : (Δ[m] : SSet.{u}) ⟶ L) :
    (Δ[n + m + 1] : SSet.{u}) ⟶ simplicialJoin K L :=
  (simplicialJoinStdIso n m).inv ≫ simplicialJoinBifunctor.map (f ×ₘ g)

private theorem joinedSimplexMap_left {n m : ℕ} {K L : SSet.{u}}
    (f : (Δ[n] : SSet.{u}) ⟶ K) (g : (Δ[m] : SSet.{u}) ⟶ L) :
    stdSimplex.map (inl' ⦋n⦌ ⦋m⦌) ≫ joinedSimplexMap f g =
      f ≫ simplicialJoinInl K L := by
  rw [joinedSimplexMap, ← simplicialJoinStdIso_inl, Category.assoc,
    Iso.hom_inv_id_assoc, simplicialJoinInl_naturality]

private theorem joinedSimplexMap_right {n m : ℕ} {K L : SSet.{u}}
    (f : (Δ[n] : SSet.{u}) ⟶ K) (g : (Δ[m] : SSet.{u}) ⟶ L) :
    stdSimplex.map (inr' ⦋n⦌ ⦋m⦌) ≫ joinedSimplexMap f g =
      g ≫ simplicialJoinInr K L := by
  rw [joinedSimplexMap, ← simplicialJoinStdIso_inr, Category.assoc,
    Iso.hom_inv_id_assoc, simplicialJoinInr_naturality]

private theorem joinedSimplexMap_naturality {n m n' m' : ℕ} {K L : SSet.{u}}
    (a : ⦋n⦌ ⟶ ⦋n'⦌) (b : ⦋m⦌ ⟶ ⦋m'⦌)
    (f : (Δ[n'] : SSet.{u}) ⟶ K) (g : (Δ[m'] : SSet.{u}) ⟶ L) :
    stdSimplex.map (tensorHomOf a b) ≫ joinedSimplexMap f g =
      joinedSimplexMap (stdSimplex.map a ≫ f) (stdSimplex.map b ≫ g) := by
  have h := simplicialJoinStdIso_naturality.{u} a b
  change _ ≫ (simplicialJoinStdIso n' m').inv ≫ _ =
    (simplicialJoinStdIso n m).inv ≫ _
  have he := congrArg (fun k ↦ (simplicialJoinStdIso n m).inv ≫ k ≫
    (simplicialJoinStdIso n' m').inv) h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at he
  rw [← Category.assoc, ← he, Category.assoc, ← Functor.map_comp]
  rfl

/-- A map on the joined endpoint blocks gives a coherent choice of twisted
arrows over pairs of simplices. -/
def twistedArrowOfJoinMap {X : SSet.{u}} (j : simplicialJoin X X ⟶ X) :
    X ⨯ X.op ⟶ twistedArrow X where
  app d := ↾fun a ↦ SSet.yonedaEquiv (X := X)
    (joinedSimplexMap
      (SSet.yonedaEquiv.symm ((prod.fst : X ⨯ X.op ⟶ X).app d a))
      (SSet.yonedaEquiv.symm (SSet.opObjEquiv ((prod.snd : X ⨯ X.op ⟶ X.op).app d a))) ≫ j)
  naturality := by
    rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ k
    apply ConcreteCategory.hom_ext
    intro a
    let f := SSet.yonedaEquiv.symm ((prod.fst : X ⨯ X.op ⟶ X).app (op ⦋n⦌) a)
    let g := SSet.yonedaEquiv.symm (SSet.opObjEquiv ((prod.snd : X ⨯ X.op ⟶ X.op).app (op ⦋n⦌) a))
    have hf := NatTrans.naturality_apply (prod.fst : X ⨯ X.op ⟶ X) k a
    have hg := NatTrans.naturality_apply (prod.snd : X ⨯ X.op ⟶ X.op) k a
    change SSet.yonedaEquiv
        (joinedSimplexMap (SSet.yonedaEquiv.symm ((prod.fst : X ⨯ X.op ⟶ X).app _ ((X ⨯ X.op).map k a)))
          (SSet.yonedaEquiv.symm (SSet.opObjEquiv ((prod.snd : X ⨯ X.op ⟶ X.op).app _ ((X ⨯ X.op).map k a)))) ≫ j) =
      X.map (twistedArrowOrdinal.map k.unop).op (SSet.yonedaEquiv (X := X) (joinedSimplexMap f g ≫ j))
    rw [hf, hg, SSet.op_map, Equiv.apply_symm_apply,
      SSet.yonedaEquiv_naturality, ← Category.assoc]
    change SSet.yonedaEquiv
        (joinedSimplexMap (SSet.yonedaEquiv.symm (X.map k _))
          (SSet.yonedaEquiv.symm (X.map (SimplexCategory.rev.map k.unop).op _)) ≫ j) =
      SSet.yonedaEquiv (stdSimplex.map (tensorHomOf k.unop (SimplexCategory.rev.map k.unop)) ≫
        joinedSimplexMap f g ≫ j)
    rw [← Category.assoc, joinedSimplexMap_naturality, SSet.yonedaEquiv_symm_naturality_left,
      SSet.yonedaEquiv_symm_naturality_left]
    rfl

/-- When the two restrictions are the identity, the joined map induces a
section of the actual twisted-arrow endpoint projection. -/
theorem twistedArrowOfJoinMap_section {X : SSet.{u}} (j : simplicialJoin X X ⟶ X)
    (hl : simplicialJoinInl X X ≫ j = 𝟙 X) (hr : simplicialJoinInr X X ≫ j = 𝟙 X) :
    twistedArrowOfJoinMap j ≫ twistedArrowProjection X = 𝟙 _ := by
  apply prod.hom_ext
  · rw [Category.assoc, twistedArrowProjection_fst, Category.id_comp]
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro a
    let f := SSet.yonedaEquiv.symm ((prod.fst : X ⨯ X.op ⟶ X).app (op ⦋n⦌) a)
    let g := SSet.yonedaEquiv.symm (SSet.opObjEquiv ((prod.snd : X ⨯ X.op ⟶ X.op).app (op ⦋n⦌) a))
    change (twistedArrowSource X).app (op ⦋n⦌) (SSet.yonedaEquiv (X := X) (joinedSimplexMap f g ≫ j)) =
      (prod.fst : X ⨯ X.op ⟶ X).app (op ⦋n⦌) a
    rw [twistedArrowSource_app, SSet.yonedaEquiv_naturality, ← Category.assoc, joinedSimplexMap_left,
      Category.assoc, hl, Category.comp_id]
    exact Equiv.apply_symm_apply _ _
  · rw [Category.assoc, twistedArrowProjection_snd, Category.id_comp]
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro a
    apply SSet.opObjEquiv.injective
    let f := SSet.yonedaEquiv.symm ((prod.fst : X ⨯ X.op ⟶ X).app (op ⦋n⦌) a)
    let g := SSet.yonedaEquiv.symm (SSet.opObjEquiv ((prod.snd : X ⨯ X.op ⟶ X.op).app (op ⦋n⦌) a))
    change SSet.opObjEquiv ((twistedArrowTarget X).app (op ⦋n⦌)
      (SSet.yonedaEquiv (X := X) (joinedSimplexMap f g ≫ j))) =
      SSet.opObjEquiv ((prod.snd : X ⨯ X.op ⟶ X.op).app (op ⦋n⦌) a)
    rw [twistedArrowTarget_app, SSet.yonedaEquiv_naturality, ← Category.assoc, joinedSimplexMap_right,
      Category.assoc, hr, Category.comp_id]
    exact Equiv.apply_symm_apply _ _

private def opJoinPointIso (K : SSet.{u}) :
    (simplicialJoin K (Δ[0] : SSet.{u})).op ≅ simplicialJoin (Δ[0] : SSet.{u}) K.op :=
  simplicialJoinOpIso K Δ[0] ≪≫
    simplicialJoinBifunctor.mapIso ((SSet.stdSimplex.opIso ⦋0⦌).prod (Iso.refl K.op))

private theorem opJoinPointIso_inr (K : SSet.{u}) :
    SSet.opFunctor.map (simplicialJoinInr K (Δ[0] : SSet.{u})) ≫ (opJoinPointIso K).hom =
      (SSet.stdSimplex.opIso ⦋0⦌).hom ≫ simplicialJoinInl Δ[0] K.op := by
  rw [opJoinPointIso, Iso.trans_hom, ← Category.assoc, simplicialJoinOpIso_inr]
  exact simplicialJoinInl_naturality (SSet.stdSimplex.opIso ⦋0⦌).hom (𝟙 K.op)

private theorem rightAnodyneExtensions_simplicialJoinInr_point (K : SSet.{u}) :
    rightAnodyneExtensions (simplicialJoinInr K (Δ[0] : SSet.{u})) := by
  intro E B p hp
  let F := SSet.opEquivalence.{u}.functor
  apply (F.hasLiftingProperty_iff_of_isEquivalence (simplicialJoinInr K Δ[0]) p).1
  let e : Arrow.mk (F.map (simplicialJoinInr K Δ[0])) ≅
      Arrow.mk (simplicialJoinInl (Δ[0] : SSet.{u}) K.op) :=
    Arrow.isoMk (SSet.stdSimplex.opIso ⦋0⦌) (opJoinPointIso K) (opJoinPointIso_inr K).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_left e (F.map p)).2
    (leftAnodyneExtensions_simplicialJoinInl_point K.op _
      ((rightFibrations_iff_op_leftFibrations p).1 hp))

private theorem exists_leftCone_of_isInitial {X K : SSet.{u}} (z : X _⦋0⦌)
    (hz : IsInitial X z) (f : K ⟶ X) :
    ∃ c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X,
      simplicialJoinInl Δ[0] K ≫ c = SSet.const z ∧ simplicialJoinInr Δ[0] K ≫ c = f := by
  let P := (Δ[0] : SSet.{u})
  let F := SSet.opFunctor.{u}
  let : F.IsEquivalence := inferInstanceAs (SSet.opEquivalence.functor.IsEquivalence)
  let e := SSet.stdSimplex.opIso.{u} ⦋0⦌
  obtain ⟨c, hK, hP⟩ := exists_rightCone_of_isFinal (SSet.opObjEquiv.symm z) hz (SSet.opFunctor.map f)
  let t : (simplicialJoin P K).op ⟶ X.op :=
    (simplicialJoinOpIso P K).hom ≫ simplicialJoinBifunctor.map (𝟙 K.op ×ₘ e.hom) ≫ c
  let g : simplicialJoin P K ⟶ X := F.preimage t
  have hg : F.map g = t := F.map_preimage t
  refine ⟨g, F.map_injective ?_, F.map_injective ?_⟩
  · change F.map (simplicialJoinInl P K ≫ g) = F.map (SSet.const z)
    rw [F.map_comp, hg]
    change SSet.opFunctor.map (simplicialJoinInl P K) ≫ t =
      SSet.opFunctor.map (SSet.const z)
    rw [opFunctor_map_const_vertex]
    dsimp only [t]
    rw [← Category.assoc, ← Category.assoc, simplicialJoinOpIso_inl, simplicialJoinInr_naturality,
      Category.assoc, hP]
  · rw [F.map_comp, hg]
    change SSet.opFunctor.map (simplicialJoinInr P K) ≫ t = SSet.opFunctor.map f
    dsimp only [t]
    rw [← Category.assoc, ← Category.assoc, simplicialJoinOpIso_inr, simplicialJoinInl_naturality,
      Category.id_comp, hK]

private theorem exists_joined_factorization_from_cones {X K L : SSet.{u}} [X.Quasicategory]
    (r : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) (l : simplicialJoin (Δ[0] : SSet.{u}) L ⟶ X)
    (agree : simplicialJoinInr K Δ[0] ≫ r = simplicialJoinInl Δ[0] L ≫ l) :
    ∃ h : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) L ⟶ X,
      simplicialJoinInl (simplicialJoin K Δ[0]) L ≫ h = r ∧
      simplicialJoinBifunctor.map (simplicialJoinInr K (Δ[0] : SSet.{u}) ×ₘ 𝟙 L) ≫ h = l := by
  let P := (Δ[0] : SSet.{u})
  let B := simplicialJoin K P
  let E := (⊥_ SSet.{u})
  let k : P ⟶ B := simplicialJoinInr K P
  let i : E ⟶ L := initial.to L
  let F := simplicialJoinBifunctor
  let a := F.map (𝟙 P ×ₘ i)
  let b := F.map (k ×ₘ 𝟙 E)
  let s := pushout.inl a b
  let t := pushout.inr a b
  let H := F.map (k ×ₘ 𝟙 L)
  let J := F.map (𝟙 B ×ₘ i)
  have comm : a ≫ H = b ≫ J := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    simp
  let v := pushout.desc H J comm
  have mi : Mono i := by
    let e : E ≅ ((⊥ : L.Subcomplex) : SSet.{u}) :=
      initialIsInitial.uniqueUpToIso SSet.Subcomplex.isInitialBot
    have he : i = e.hom ≫ (⊥ : L.Subcomplex).ι := initialIsInitial.hom_ext _ _
    rw [he]
    infer_instance
  let : Mono i := mi
  have hs : s ≫ v = H := pushout.inl_desc _ _ _
  have ht : t ≫ v = J := pushout.inr_desc _ _ _
  have han := innerAnodyneExtensions_of_isPushout_of_rightAnodyne_join k
    (rightAnodyneExtensions_simplicialJoinInr_point K) i (IsPushout.of_hasPushout a b) hs ht
  let : IsIso (simplicialJoinInl B E) := isIso_simplicialJoinInl_initial B
  let : IsIso (simplicialJoinInl P E) := isIso_simplicialJoinInl_initial P
  let e := asIso (simplicialJoinInl B E)
  let r' := e.inv ≫ r
  have glue : a ≫ l = b ≫ r' := by
    apply (cancel_epi (simplicialJoinInl P E)).1
    change simplicialJoinInl P E ≫ F.map (𝟙 P ×ₘ i) ≫ l =
      simplicialJoinInl P E ≫ F.map (k ×ₘ 𝟙 E) ≫ e.inv ≫ r
    rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
      simplicialJoinInl_naturality, Category.id_comp, Category.assoc,
      show simplicialJoinInl B E ≫ e.inv ≫ r = r from e.hom_inv_id_assoc r]
    exact agree.symm
  let boundary := pushout.desc l r' glue
  let : SSet.InnerFibration (terminal.from X) := (SSet.quasicategory_iff_innerFibration X).1 inferInstance
  have lift := han (terminal.from X) (SSet.mem_innerFibrations _)
  have sq : CommSq boundary v (terminal.from X) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨w⟩ := (lift.sq_hasLift sq).exists_lift
  have hleft : H ≫ w.l = l := by
    rw [← hs, Category.assoc, w.fac_left]
    exact pushout.inl_desc _ _ _
  have hright : J ≫ w.l = r' := by
    rw [← ht, Category.assoc, w.fac_left]
    exact pushout.inr_desc _ _ _
  have hJ : e.hom ≫ J = simplicialJoinInl B L := by
    change simplicialJoinInl B E ≫ F.map (𝟙 B ×ₘ i) = _
    rw [simplicialJoinInl_naturality, Category.id_comp]
  refine ⟨w.l, ?_, hleft⟩
  rw [← hJ, Category.assoc, hright]
  exact e.hom_inv_id_assoc r

private def joinedLongEdgeMap {X : SSet.{u}}
    (h : simplicialJoin (simplicialJoin X (Δ[0] : SSet.{u})) X ⟶ X) :
    simplicialJoin X X ⟶ X :=
  simplicialJoinBifunctor.map (simplicialJoinInl X (Δ[0] : SSet.{u}) ×ₘ 𝟙 X) ≫ h

private def joinedMiddleVertex {X : SSet.{u}} :
    (Δ[0] : SSet.{u}) ⟶ simplicialJoin (simplicialJoin X (Δ[0] : SSet.{u})) X :=
  simplicialJoinInr X Δ[0] ≫ simplicialJoinInl (simplicialJoin X Δ[0]) X

private theorem joinedMiddleVertex_from_right {X : SSet.{u}} :
    simplicialJoinInl (Δ[0] : SSet.{u}) X ≫
      simplicialJoinBifunctor.map (simplicialJoinInr X (Δ[0] : SSet.{u}) ×ₘ 𝟙 X) =
      (joinedMiddleVertex : (Δ[0] : SSet.{u}) ⟶ _) :=
  simplicialJoinInl_naturality _ _

private theorem joinedLongEdgeMap_left {X : SSet.{u}}
    (h : simplicialJoin (simplicialJoin X (Δ[0] : SSet.{u})) X ⟶ X)
    (r : simplicialJoin X (Δ[0] : SSet.{u}) ⟶ X)
    (hl : simplicialJoinInl (simplicialJoin X Δ[0]) X ≫ h = r)
    (hr : simplicialJoinInl X Δ[0] ≫ r = 𝟙 X) :
    simplicialJoinInl X X ≫ joinedLongEdgeMap h = 𝟙 X := by
  rw [joinedLongEdgeMap, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hl, hr]

private theorem joinedLongEdgeMap_right {X : SSet.{u}}
    (h : simplicialJoin (simplicialJoin X (Δ[0] : SSet.{u})) X ⟶ X)
    (l : simplicialJoin (Δ[0] : SSet.{u}) X ⟶ X)
    (hl : simplicialJoinBifunctor.map (simplicialJoinInr X (Δ[0] : SSet.{u}) ×ₘ 𝟙 X) ≫ h = l)
    (hr : simplicialJoinInr Δ[0] X ≫ l = 𝟙 X) :
    simplicialJoinInr X X ≫ joinedLongEdgeMap h = 𝟙 X := by
  rw [joinedLongEdgeMap, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  rw [← hr, ← hl, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

private def triangleFromJoinedFactorization {X : SSet.{u}}
    (h : simplicialJoin (simplicialJoin X (Δ[0] : SSet.{u})) X ⟶ X) (x y : X _⦋0⦌) :
    (Δ[2] : SSet.{u}) ⟶ X :=
  joinedSimplexMap (n := 1) (m := 0)
    (joinedSimplexMap (n := 0) (m := 0) (SSet.const x) (𝟙 (Δ[0] : SSet.{u})))
    (SSet.const y) ≫ h

private theorem triangleFromJoinedFactorization_middle {X : SSet.{u}}
    (h : simplicialJoin (simplicialJoin X (Δ[0] : SSet.{u})) X ⟶ X) (x y : X _⦋0⦌) :
    stdSimplex.map (SimplexCategory.δ (0 : Fin 2) ≫ inl' ⦋1⦌ ⦋0⦌) ≫
      triangleFromJoinedFactorization h x y = joinedMiddleVertex ≫ h := by
  have he : SimplexCategory.δ (0 : Fin 2) = inr' ⦋0⦌ ⦋0⦌ := by decide
  rw [triangleFromJoinedFactorization, he, Functor.map_comp, Category.assoc,
    ← Category.assoc (stdSimplex.map (inl' ⦋1⦌ ⦋0⦌)), joinedSimplexMap_left,
    ← Category.assoc, ← Category.assoc (stdSimplex.map (inr' ⦋0⦌ ⦋0⦌)),
    joinedSimplexMap_right, Category.id_comp, joinedMiddleVertex]

private theorem triangleFromJoinedFactorization_longEdge {X : SSet.{u}}
    (h : simplicialJoin (simplicialJoin X (Δ[0] : SSet.{u})) X ⟶ X) (x y : X _⦋0⦌) :
    stdSimplex.δ (1 : Fin 3) ≫ triangleFromJoinedFactorization h x y =
      joinedSimplexMap (n := 0) (m := 0) (SSet.const x) (SSet.const y) ≫ joinedLongEdgeMap h := by
  have he : SimplexCategory.δ (1 : Fin 3) = tensorHomOf (inl' ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌) := by
    decide
  rw [triangleFromJoinedFactorization, joinedLongEdgeMap, CosimplicialObject.δ, he,
    ← Category.assoc, joinedSimplexMap_naturality, joinedSimplexMap_left,
    show stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 _ from stdSimplex.map_id _,
    Category.id_comp]
  simp only [joinedSimplexMap, Category.assoc, ← Functor.map_comp_assoc]
  rfl

/-- A zero vertex in a quasicategory gives a coherent section of the actual
twisted-arrow endpoint projection. Each selected edge is the long edge
of the zero triangle obtained from the same joined factorization. -/
theorem exists_twistedArrowZeroSection {X : SSet.{u}} [X.Quasicategory]
    (z : X _⦋0⦌) (hz : LeanFormalizations.Quasicategories.IsZero X z) :
    ∃ h : simplicialJoin (simplicialJoin X (Δ[0] : SSet.{u})) X ⟶ X,
      simplicialJoinInr X Δ[0] ≫ simplicialJoinInl (simplicialJoin X Δ[0]) X ≫ h =
        SSet.const z ∧
      ∃ s : X ⨯ X.op ⟶ twistedArrow X,
        s = twistedArrowOfJoinMap
          (simplicialJoinBifunctor.map (simplicialJoinInl X (Δ[0] : SSet.{u}) ×ₘ 𝟙 X) ≫ h) ∧
        s ≫ twistedArrowProjection X = 𝟙 _ ∧
        ∀ a : (X ⨯ X.op) _⦋0⦌,
          ∃ T : (Δ[2] : SSet.{u}) ⟶ X,
            stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ T = SSet.const z ∧
            stdSimplex.δ (1 : Fin 3) ≫ T =
              (SSet.yonedaEquiv (X := X)).symm (s.app (op ⦋0⦌) a) := by
  obtain ⟨r, hrX, hrZ⟩ := exists_rightCone_of_isFinal z hz.2 (𝟙 X)
  obtain ⟨l, hlZ, hlX⟩ := exists_leftCone_of_isInitial z hz.1 (𝟙 X)
  obtain ⟨h, hhL, hhR⟩ := exists_joined_factorization_from_cones r l (hrZ.trans hlZ.symm)
  have hm : joinedMiddleVertex ≫ h = SSet.const z := by
    rw [joinedMiddleVertex, Category.assoc, hhL, hrZ]
  let s := twistedArrowOfJoinMap (joinedLongEdgeMap h)
  refine ⟨h, by simpa only [joinedMiddleVertex, Category.assoc] using hm, s, rfl,
    twistedArrowOfJoinMap_section _ (joinedLongEdgeMap_left h r hhL hrX)
    (joinedLongEdgeMap_right h l hhR hlX), fun a ↦ ?_⟩
  let x := (prod.fst : X ⨯ X.op ⟶ X).app (op ⦋0⦌) a
  let y := SSet.opObjEquiv ((prod.snd : X ⨯ X.op ⟶ X.op).app (op ⦋0⦌) a)
  refine ⟨triangleFromJoinedFactorization h x y, ?_, ?_⟩
  · have he : SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 =
        SimplexCategory.δ (0 : Fin 2) ≫ inl' ⦋1⦌ ⦋0⦌ := by decide
    rw [he, triangleFromJoinedFactorization_middle, hm]
  · rw [triangleFromJoinedFactorization_longEdge]
    change joinedSimplexMap (n := 0) (m := 0) (SSet.const x) (SSet.const y) ≫ joinedLongEdgeMap h =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv
        (joinedSimplexMap (n := 0) (m := 0) (SSet.yonedaEquiv.symm x)
          (SSet.yonedaEquiv.symm y) ≫ joinedLongEdgeMap h))
    rw [Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]

end

end LeanFormalizations.Quasicategories
