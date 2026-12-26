module

public import LeanFormalizations.Quasicategories.SimplicialLocalFibration
public import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Adjusting a simplicial equivalence over a fixed base object

In [HTT A.3.2.24, the new-object reduction](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap0-appendix.tex#L3601-L3625),
object labels are adjusted before any hom cells are attached. The final equivalence
has to project to the identity **vertex**, not just to its component. Precomposition
by the chosen lifted equivalence compares strict fibres of the two original hom maps;
taking a homotopy inverse on those fibres keeps the entire triangle edge stationary
in the base. Only the composite needs to lift equivalence vertices; the intermediate
functor is used on homs.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits HomotopicalAlgebra MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w w' t

namespace LeanFormalizations.Quasicategories.VerticalObjectAdjustment

open SimplicialComponents SimplicialLocalFibration
noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type v} {D : Type w} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]

/-- A vertex of an original enriched hom. -/
abbrev Vtx (x y : C) := (x ⟶[SSet.{u}] y) _⦋0⦌

/-- Composition evaluated at the two specified vertices. -/
def mul {x y z : C} (f : Vtx x y) (g : Vtx y z) : Vtx x z := (eComp SSet x y z).app _ (f, g)

/-- The enriched identity vertex. -/
def one (x : C) : Vtx x x := (eId SSet x).app _ PUnit.unit

/-- The identity between propositionally equal endpoints. -/
def unitAlong {x y : C} (h : x = y) : Vtx x y := h ▸ one x

/-- Precomposition by a specified vertex, on the actual simplicial homs. -/
def pre {x y : C} (f : Vtx x y) (z : C) : (y ⟶[SSet] z) ⟶ (x ⟶[SSet] z) :=
  lift (SSet.const f) (𝟙 _) ≫ eComp SSet x y z

private theorem const_zero {A X : SSet.{u}} (f : X _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const (X := A) f).app _ a = f := by
  change X.map _ f = f
  rw [show (⦋0⦌.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from congrArg Quiver.Hom.op (Subsingleton.elim _ (𝟙 ⦋0⦌)),
    Functor.map_id_apply]

@[simp] theorem pre_zero {x y z : C} (f : Vtx x y) (g : Vtx y z) : (pre f z).app _ g = mul f g := by
  change (eComp SSet x y z).app _ ((SSet.const (X := y ⟶[SSet] z) f).app _ g, g) = _
  rw [const_zero]; rfl

@[simp] theorem pre_one (x z : C) : pre (one x) z = 𝟙 _ := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro b
  have he := (eId SSet x).naturality_apply (d.unop.const ⦋0⦌ 0).op PUnit.unit
  change (eComp SSet x x z).app d (((x ⟶[SSet] x).map _ (one x)), b) = b
  rw [show (x ⟶[SSet] x).map (d.unop.const ⦋0⦌ 0).op (one x) = (eId SSet x).app d PUnit.unit from he.symm]
  exact congrArg (fun k : (x ⟶[SSet] z) ⟶ (x ⟶[SSet] z) ↦ k.app d b) (e_id_comp SSet x z)

theorem pre_mul {x y z : C} (a : Vtx x y) (b : Vtx y z) (s : C) :
    pre (mul a b) s = pre b s ≫ pre a s := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro c
  let m := (d.unop.const ⦋0⦌ 0).op
  let a' := (x ⟶[SSet] y).map m a
  let b' := (y ⟶[SSet] z).map m b
  have h : (x ⟶[SSet] z).map m (mul a b) = (eComp SSet x y z).app d (a', b') :=
    (congrArg (fun k : ((x ⟶[SSet] y) ⊗ (y ⟶[SSet] z)).obj (op ⦋0⦌) ⟶ (x ⟶[SSet] z).obj d ↦
      k (a, b)) ((eComp SSet x y z).naturality m)).symm
  change (eComp SSet x z s).app d ((x ⟶[SSet] z).map m (mul a b), c) = _
  rw [h]
  exact congrArg (fun k : ((x ⟶[SSet] y) ⊗ ((y ⟶[SSet] z) ⊗ (z ⟶[SSet] s))) ⟶ (x ⟶[SSet] s) ↦
    k.app d (a', b', c)) (e_assoc SSet x y z s)

/-- The comparison on homs commutes with precomposition on the original vertex. -/
theorem pre_map (F : EnrichedFunctor SSet.{u} C D) {x y : C} (a : Vtx x y) (z : C) :
    pre a z ≫ F.map x z = F.map y z ≫ pre ((F.map x y).app _ a) (F.obj z) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro b
  let m := (d.unop.const ⦋0⦌ 0).op
  have h := congrArg (fun k : ((x ⟶[SSet] y) ⊗ (y ⟶[SSet] z)) ⟶ (F.obj x ⟶[SSet] F.obj z) ↦
    k.app d ((x ⟶[SSet] y).map m a, b)) (F.map_comp x y z)
  change _ = (eComp SSet _ _ _).app d ((F.map x y).app d ((x ⟶[SSet] y).map m a), (F.map y z).app d b) at h
  rw [(F.map x y).naturality_apply m a] at h
  exact h

-- As in `RightFibrationComponentQuotient`, pass a zigzag through the homotopy
-- groupoid, then take a single edge with the original endpoints.
private theorem path_of_class {X : SSet.{u}} [X.KanComplex] {x y : X _⦋0⦌}
    (h : π₀.mk x = π₀.mk y) : Nonempty (Edge x y) := by
  let : IsGroupoid X.HomotopyCategory := ((kanComplex_iff_quasicategory_and_isGroupoid X).1 inferInstance).2
  have path : Nonempty (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) := by
    have chain := (π₀.mk_eq_mk_iff x y).1 h
    clear h
    induction chain with
    | rel _ _ e => exact ⟨HomotopyCategory.homMk e.some⟩
    | refl => exact ⟨𝟙 _⟩
    | symm _ _ _ ih => exact ⟨inv ih.some⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.some ≫ ih₂.some⟩
  obtain ⟨a, _⟩ := exists_edge_of_homotopyCategory_hom path.some
  exact ⟨a⟩

/-- A path in a hom gives a cylinder homotopy of its two precomposition maps. -/
def preHomotopy {x y : C} {a b : Vtx x y} (e : Edge a b) (z : C) : SSet.Homotopy (pre a z) (pre b z) := by
  let H := (y ⟶[SSet.{u}] z)
  let q := SSet.yonedaEquiv.symm e.edge
  let t : H ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  have h₀ : SSet.const (X := H) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ q = SSet.const a := by
    rw [← SSet.comp_const t, ← stdSimplex.δ_one_eq_const, Category.assoc, Edge.δ_one_yonedaEquiv_symm,
      yonedaEquiv_symm_zero, SSet.comp_const]
  have h₁ : SSet.const (X := H) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ q = SSet.const b := by
    rw [← SSet.comp_const t, ← stdSimplex.δ_zero_eq_const, Category.assoc, Edge.δ_zero_yonedaEquiv_symm,
      yonedaEquiv_symm_zero, SSet.comp_const]
  refine simplicialHomotopyOfCylinder (lift (snd H Δ[1] ≫ q) (fst H Δ[1]) ≫ eComp SSet x y z) ?_ ?_
  · rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ι₀_snd_assoc, h₀, ι₀_fst]; rfl
  · rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ι₁_snd_assoc, h₁, ι₁_fst]; rfl

/-- Equivalence of the input vertex in the component category suffices; it does not
need a two-sided strict inverse in degree zero. -/
theorem pre_inverse {x y : C} (a : Vtx x y) [ha : IsIso (homMk a)]
    [(x ⟶[SSet] x).KanComplex] [(y ⟶[SSet] y).KanComplex] (z : C) : HasSimplicialHomotopyInverse (pre a z) := by
  obtain ⟨b, hb⟩ := homMk_surjective y x (inv (homMk a))
  have eq₀ : homMk (mul b a) = homMk (one y) := by rw [mul, one, ← homMk_comp, hb, IsIso.inv_hom_id, homMk_id]
  have eq₁ : homMk (mul a b) = homMk (one x) := by rw [mul, one, ← homMk_comp, hb, IsIso.hom_inv_id, homMk_id]
  obtain ⟨e₀⟩ := path_of_class (X := y ⟶[SSet.{u}] y) (x := mul b a) (y := one y) eq₀
  obtain ⟨e₁⟩ := path_of_class (X := x ⟶[SSet.{u}] x) (x := mul a b) (y := one x) eq₁
  refine ⟨pre b z, ?_, ?_⟩
  · rw [← pre_mul, ← pre_one y z]; exact ⟨preHomotopy e₀ z⟩
  · rw [← pre_mul, ← pre_one x z]; exact ⟨preHomotopy e₁ z⟩

/-- Evaluating a simplicial homotopy on one vertex gives an oriented edge. -/
def atVertex {A B : SSet.{u}} {f g : A ⟶ B} (H : SSet.Homotopy f g) (x : A _⦋0⦌) :
    Edge (f.app _ x) (g.app _ x) := by
  let d : Edge ((ι₀ (X := A)).app _ x) ((ι₁ (X := A)).app _ x) :=
    Edge.mk ((Edge.id x).edge, stdSimplex.edge 1 0 1 (by decide))
      (Prod.ext (Edge.id x).src_eq (stdSimplex.obj₀Equiv.injective rfl))
      (Prod.ext (Edge.id x).tgt_eq (stdSimplex.obj₀Equiv.injective rfl))
  let k := d.map H.h
  exact Edge.mk k.edge (k.src_eq.trans (congrArg (fun p : A ⟶ B ↦ p.app _ x) H.h₀))
    (k.tgt_eq.trans (congrArg (fun p : A ⟶ B ↦ p.app _ x) H.h₁))

/-- Reflect a specified vertex through a comparison of strict fibres. The path in
`B` is sent to a *degenerate edge*, not just to an edge with equal endpoints. -/
theorem vertexOver {A B S T : SSet.{u}} [A.KanComplex] [B.KanComplex] [S.KanComplex] [T.KanComplex]
    {p : A ⟶ S} {q : B ⟶ T} [Fibration p] [Fibration q] {f : A ⟶ B} {g : S ⟶ T}
    (w : f ≫ q = p ≫ g) (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g)
    (s : S _⦋0⦌) (b : B _⦋0⦌) (hs : g.app _ s = q.app _ b) :
    ∃ a : A _⦋0⦌, p.app _ a = s ∧ ∃ e : Edge (f.app _ a) b,
      q.app _ e.edge = T.σ 0 (q.app _ b) := by
  let I := (Δ[0] : SSet.{u})
  let c : I ⟶ S := SSet.const s
  let c' : I ⟶ T := SSet.const (q.app _ b)
  have h : 𝟙 I ≫ c' = c ≫ g := by
    change 𝟙 I ≫ SSet.const (q.app _ b) = SSet.const s ≫ g
    rw [Category.id_comp, SSet.const_comp, hs]
  let : I.KanComplex := by
    apply (isFibrant_iff _).2
    let e : I ≅ ⊤_ SSet.{u} := stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
    rw [show terminal.from I = e.hom from terminal.hom_ext _ _]; infer_instance
  let m := pullback.map p c q c' f (𝟙 I) g w.symm h.symm
  have hm : HasSimplicialHomotopyInverse m := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (𝟙 I) f g h w (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _)) hf hg
  let pt : I ⟶ pullback q c' := pullback.lift (SSet.const b) (𝟙 I) (by rw [Category.id_comp, SSet.const_comp])
  let z := pt.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hz : (pullback.fst q c').app _ z = b := (congrArg
    (fun k : I ⟶ B ↦ k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) (pullback.lift_fst ..)).trans (const_zero ..)
  obtain ⟨r, _, ⟨H⟩⟩ := hm
  let z₀ := r.app _ z
  let a := (pullback.fst p c).app _ z₀
  have ha : p.app _ a = s := (congrArg (fun k : pullback p c ⟶ S ↦ k.app _ z₀)
    (pullback.condition (f := p) (g := c))).trans (const_zero ..)
  let path := atVertex H z
  let e := path.map (pullback.fst q c')
  have start : (pullback.fst q c').app _ (m.app _ z₀) = f.app _ a := congrArg
    (fun k : pullback p c ⟶ B ↦ k.app _ z₀) (pullback.lift_fst ..)
  refine ⟨a, ha, Edge.mk e.edge (e.src_eq.trans start) (e.tgt_eq.trans hz), ?_⟩
  have he := congrArg (fun k : pullback q c' ⟶ T ↦ k.app _ path.edge) (pullback.condition (f := q) (g := c'))
  refine he.trans ?_
  change T.map (⦋1⦌.const ⦋0⦌ 0).op _ = T.map (SimplexCategory.σ (0 : Fin 1)).op _
  rw [show ⦋1⦌.const ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) from Subsingleton.elim ..]

@[simp] theorem mul_unitAlong {x y z : C} (a : Vtx x y) (h : y = z) :
    mul a (unitAlong h) = (h ▸ a : Vtx x z) := by
  subst z
  exact congrArg (fun k : (x ⟶[SSet] y) ⟶ (x ⟶[SSet] y) ↦ k.app _ a) (e_comp_id SSet x y)

/-- Divide `e` on the left by an equivalence `a` whose base image agrees with
that of `e` after transporting the target. The correcting vertex lies over the exact
unit, and the triangle commutes up to an edge over the *constant* base image. -/
theorem verticalFactor (P : EnrichedFunctor SSet.{u} C D)
    (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (hP : ∀ x y, Fibration (P.map x y)) {x y z : C} (a : Vtx x y) (e : Vtx x z)
    [IsIso (homMk a)] [IsIso (homMk e)] (h : P.obj y = P.obj z)
    (he : (h ▸ (P.map x y).app _ a : Vtx (P.obj x) (P.obj z)) = (P.map x z).app _ e) :
    ∃ l : Vtx y z, IsIso (homMk l) ∧ (P.map y z).app _ l = unitAlong h ∧
      ∃ γ : Edge (mul a l) e, (P.map x z).app _ γ.edge = (P.obj x ⟶[SSet] P.obj z).σ 0 ((P.map x z).app _ e) := by
  let b := (P.map x y).app _ a
  let : IsIso (homMk b) := inferInstanceAs (IsIso ((componentFunctor P).map (homMk a)))
  have same : (pre b (P.obj z)).app _ (unitAlong h) = (P.map x z).app _ e := by
    rw [pre_zero, mul_unitAlong]; exact he
  obtain ⟨l, hl, γ, hγ⟩ := vertexOver (pre_map P a z) (pre_inverse a z) (pre_inverse b (P.obj z)) (unitAlong h) e same
  let δ : Edge (mul a l) e := Edge.mk γ.edge (γ.src_eq.trans (pre_zero a l)) γ.tgt_eq
  have eq : homMk a ≫ homMk l = homMk e := (homMk_comp a l).trans (π₀.sound δ)
  let : IsIso (homMk a ≫ homMk l) := eq.symm ▸ inferInstanceAs (IsIso (homMk e))
  exact ⟨l, IsIso.of_isIso_comp_left (homMk a) _, hl, δ, hγ⟩

section Adjustment

variable {A : Type w'} [EnrichedCategory SSet.{u} A] (U : EnrichedFunctor SSet.{u} A C)
  (P : EnrichedFunctor SSet.{u} C D)

/-- Both the lift of the original image and the strictly vertical correcting equivalence.
The last field records stationarity of the triangle homotopy in the base. -/
structure Adjustment {x : A} {b : C} (e : Vtx (U.obj x) b) where
  obj : A
  over : P.obj (U.obj obj) = P.obj b
  lead : Vtx x obj
  leadIso : IsIso (homMk lead)
  lead_over : (over ▸ (P.map (U.obj x) (U.obj obj)).app _ ((U.map x obj).app _ lead) :
      Vtx (P.obj (U.obj x)) (P.obj b)) = (P.map (U.obj x) b).app _ e
  vertical : Vtx (U.obj obj) b
  verticalIso : IsIso (homMk vertical)
  vertical_over : (P.map (U.obj obj) b).app _ vertical = unitAlong over
  triangle : Edge (mul ((U.map x obj).app _ lead) vertical) e
  stationary : (P.map (U.obj x) b).app _ triangle.edge =
    (P.obj (U.obj x) ⟶[SSet] P.obj b).σ 0 ((P.map (U.obj x) b).app _ e)

/-- Adjust the given object lift without replacing the specified comparison vertex `e`.
The source and target object universes are independent of the simplicial hom universe. -/
theorem exists_adjustment (hF : IsLocalFibration (U.comp SSet P))
    (hP : ∀ x y, Fibration (P.map x y)) (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) {x : A} {b : C} (e : Vtx (U.obj x) b)
    [IsIso (homMk e)] : Nonempty (Adjustment U P e) := by
  let pe := (P.map (U.obj x) b).app _ e
  have hpe : IsIso (homMk pe) := inferInstanceAs (IsIso ((componentFunctor P).map (homMk e)))
  obtain ⟨t, ht, a, ha, hh⟩ := ((isLocalFibration_iff _).1 hF).2 x (P.obj b) pe hpe
  let ua := (U.map x t).app _ a
  let : IsIso (homMk ua) := inferInstanceAs (IsIso ((componentFunctor U).map (homMk a)))
  obtain ⟨l, hl, h₀, γ, hγ⟩ := verticalFactor P hC hD hP ua e ht hh
  exact ⟨⟨t, ht, a, ha, hh, l, hl, h₀, γ, hγ⟩⟩

/-- Simultaneously choose the new labels under essential surjectivity on components.
No equality between `U.obj (t i)` and `b i` is required, only equality after `P`. -/
theorem choose_vertical_labels (hF : IsLocalFibration (U.comp SSet P))
    (hP : ∀ x y, Fibration (P.map x y)) (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) [(componentFunctor U).EssSurj]
    {I : Type t} (b : I → C) :
    ∃ (s : I → A) (h : ∀ i, P.obj (U.obj (s i)) = P.obj (b i)) (l : ∀ i, Vtx (U.obj (s i)) (b i)),
      ∀ i, IsIso (homMk (l i)) ∧ (P.map _ _).app _ (l i) = unitAlong (h i) := by
  classical
  have each (i : I) : ∃ (s : A) (h : P.obj (U.obj s) = P.obj (b i)) (l : Vtx (U.obj s) (b i)),
      IsIso (homMk l) ∧ (P.map _ _).app _ l = unitAlong h := by
    let x : A := (componentFunctor U).objPreimage (of (b i))
    let k := (componentFunctor U).objObjPreimageIso (of (b i))
    obtain ⟨e, he⟩ := homMk_surjective (U.obj x) (b i) k.hom
    let : IsIso (homMk e) := he.symm ▸ inferInstanceAs (IsIso k.hom)
    obtain ⟨q⟩ := exists_adjustment U P hF hP hC hD e
    exact ⟨q.obj, q.over, q.vertical, q.verticalIso, q.vertical_over⟩
  choose s h l hl using each
  exact ⟨s, h, l, hl⟩

end Adjustment

end
end LeanFormalizations.Quasicategories.VerticalObjectAdjustment
