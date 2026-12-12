module

public import LeanFormalizations.Quasicategories.BasedKanMappingLoops
public import LeanFormalizations.Quasicategories.PointFatJoinAdjunction
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Naturality of based loop models

The repeated pullback of a pointed Kan fibration with contractible total space
compares with the based loop model by natural maps. Fixed-source paths in
the total space give the intermediate diagram. See Lurie, *Higher Algebra*,
Remark 1.1.2.8, and Cnossen, *Stable Homotopy Theory and Higher Algebra*,
Lemma 4.1.7 via Lemma 2.4.8.
-/

public section

open CategoryTheory CategoryTheory.Functor HomotopicalAlgebra Limits MorphismProperty Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace LeanFormalizations.Quasicategories

open SSet KanHomotopyCategory

noncomputable section

/-- Evaluation of the free endpoint of actual fixed-source paths is natural. -/
@[expose]
def fixedSourceArrowsTargetNatTrans : fixedSourceArrowsFunctor.{u} ⟶ (Under.forget (Δ[0] : SSet.{u})) where
  app X := fixedSourceArrowsTarget (SSet.yonedaEquiv X.hom)
  naturality {X Y} g := by
    change fixedSourceArrowsMap g ≫ fixedSourceArrowsTarget _ = fixedSourceArrowsTarget _ ≫ g.right
    have h := fixedSourceArrowsMap_onCylinder g (𝟙 _)
    rw [Category.id_comp] at h
    rw [← fixedSourceArrowsHomEquiv_target, h, ← Category.assoc,
      fixedSourceArrowsHomEquiv_target, Category.id_comp]

variable {J : Type v} [Category.{w} J]

private abbrev underlying (E : J ⥤ (Under (Δ[0] : SSet.{u}))) : J ⥤ SSet.{u} :=
  E ⋙ (Under.forget (Δ[0] : SSet.{u}))

private abbrev pointDiagram (J : Type v) [Category.{w} J] : J ⥤ SSet.{u} :=
  (Functor.const J).obj (Δ[0] : SSet.{u})

private def diagramPoint (E : J ⥤ (Under (Δ[0] : SSet.{u}))) : pointDiagram J ⟶ underlying E where
  app j := (E.obj j).hom
  naturality {i j} g := by
    change 𝟙 _ ≫ (E.obj j).hom = (E.obj i).hom ≫ (E.map g).right
    rw [Category.id_comp, Under.w]

private abbrev pathTarget (E : J ⥤ (Under (Δ[0] : SSet.{u}))) :
    E ⋙ fixedSourceArrowsFunctor.{u} ⟶ underlying E :=
  whiskerLeft E fixedSourceArrowsTargetNatTrans

/-- A diagram of pointed Kan complexes gives a diagram of strict based path fibers. -/
def basedLoopDiagram (E : J ⥤ (Under (Δ[0] : SSet.{u}))) : J ⥤ SSet.{u} :=
  pullback (pathTarget E) (diagramPoint E)

private theorem pointMap {E M : J ⥤ (Under (Δ[0] : SSet.{u}))} (p : E ⟶ M) :
    diagramPoint E ≫ whiskerRight p (Under.forget (Δ[0] : SSet.{u})) = diagramPoint M := by
  apply NatTrans.ext
  funext j
  exact Under.w (p.app j)

private theorem pathTarget_naturality {E M : J ⥤ (Under (Δ[0] : SSet.{u}))} (p : E ⟶ M) :
    whiskerRight p fixedSourceArrowsFunctor ≫ pathTarget M =
      pathTarget E ≫ whiskerRight p (Under.forget (Δ[0] : SSet.{u})) := by
  apply NatTrans.ext
  funext j
  exact fixedSourceArrowsTargetNatTrans.naturality (p.app j)

/-- At each index, the based loop diagram is canonically the strict cylinder
with both endpoints fixed at the given vertex. -/
def basedLoopDiagramObjIso (E : J ⥤ (Under (Δ[0] : SSet.{u}))) (j : J) :
    (basedLoopDiagram E).obj j ≅
      cylinderMappingFiber (SSet.yonedaEquiv (E.obj j).hom) (SSet.yonedaEquiv (E.obj j).hom) :=
  pullbackObjIso (pathTarget E) (diagramPoint E) j ≪≫
    pullback.congrHom rfl (pointHom_eq_const (E.obj j)) ≪≫ fixedSourceTargetFiberIso _ _

private theorem basedLoopDiagramObjIso_onCylinder (E : J ⥤ Under (Δ[0] : SSet.{u}))
    (j : J) {T : SSet.{u}} (a : T ⟶ (basedLoopDiagram E).obj j) :
    (cylinderMappingFiberHomEquiv (SSet.yonedaEquiv (E.obj j).hom) (SSet.yonedaEquiv (E.obj j).hom)
      (a ≫ (basedLoopDiagramObjIso E j).hom)).val =
      (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv (E.obj j).hom)
        (a ≫ (pullback.fst (pathTarget E) (diagramPoint E)).app j)).val := by
  let x := SSet.yonedaEquiv (E.obj j).hom
  let e := pullbackObjIso (pathTarget E) (diagramPoint E) j
  let k := pullback.congrHom (rfl : (pathTarget E).app j = _) (pointHom_eq_const (E.obj j))
  change (cylinderMappingFiberHomEquiv x x
    (a ≫ e.hom ≫ k.hom ≫ (fixedSourceTargetFiberIso x x).hom)).val = _
  erw [← Category.assoc, ← Category.assoc, fixedSourceTargetFiberIso_computation,
    Category.assoc, Category.assoc, pullback.congrHom_hom, pullback.lift_fst,
    Category.comp_id, pullbackObjIso_hom_comp_fst]

/-- Under the canonical object isomorphisms, the map of based loops along an
index arrow postcomposes every cylinder with the underlying pointed map.
Both endpoints are fixed at the specified vertex at each index. -/
theorem basedLoopDiagram_map_onCylinder (E : J ⥤ Under (Δ[0] : SSet.{u}))
    {i j : J} (g : i ⟶ j) {T : SSet.{u}} (a : T ⟶ (basedLoopDiagram E).obj i) :
    (cylinderMappingFiberHomEquiv (SSet.yonedaEquiv (E.obj j).hom) (SSet.yonedaEquiv (E.obj j).hom)
      (a ≫ (basedLoopDiagram E).map g ≫ (basedLoopDiagramObjIso E j).hom)).val =
      (cylinderMappingFiberHomEquiv (SSet.yonedaEquiv (E.obj i).hom) (SSet.yonedaEquiv (E.obj i).hom)
        (a ≫ (basedLoopDiagramObjIso E i).hom)).val ≫ (E.map g).right := by
  erw [← Category.assoc, basedLoopDiagramObjIso_onCylinder, basedLoopDiagramObjIso_onCylinder,
    Category.assoc, (pullback.fst (pathTarget E) (diagramPoint E)).naturality g, ← Category.assoc]
  exact fixedSourceArrowsMap_onCylinder (E.map g) _

/-- A diagram of Kan complexes with each map sent to its simplicial homotopy class. -/
def kanDiagram (E : J ⥤ SSet.{u}) (hE : ∀ j, (E.obj j).KanComplex) :
    J ⥤ KanHomotopyCategory.{u} where
  obj j := ⟨E.obj j, hE j⟩
  map f := classOf (E.map f)
  map_id j := by rw [E.map_id, classOf_id]
  map_comp {i j k} f g := by
    change classOf (X := ⟨E.obj i, hE i⟩) (Y := ⟨E.obj k, hE k⟩) (E.map (f ≫ g)) =
      classOf (X := ⟨E.obj i, hE i⟩) (Y := ⟨E.obj j, hE j⟩) (E.map f) ≫
      classOf (X := ⟨E.obj j, hE j⟩) (Y := ⟨E.obj k, hE k⟩) (E.map g)
    rw [← classOf_comp, E.map_comp]

private def kanDiagramMap {E M : J ⥤ SSet.{u}} {hE : ∀ j, (E.obj j).KanComplex}
    {hM : ∀ j, (M.obj j).KanComplex} (f : E ⟶ M) : kanDiagram E hE ⟶ kanDiagram M hM where
  app j := classOf (f.app j)
  naturality {i j} g := by
    let X (k : J) : KanHomotopyCategory.{u} := ⟨E.obj k, hE k⟩
    let Y (k : J) : KanHomotopyCategory.{u} := ⟨M.obj k, hM k⟩
    change classOf (X := X i) (Y := X j) (E.map g) ≫ classOf (X := X j) (Y := Y j) (f.app j) =
      classOf (X := X i) (Y := Y i) (f.app i) ≫ classOf (X := Y i) (Y := Y j) (M.map g)
    rw [← classOf_comp, ← classOf_comp, f.naturality]

private def isoOfPointwiseHomotopyInverses {E M : J ⥤ SSet.{u}}
    {hE : ∀ j, (E.obj j).KanComplex} {hM : ∀ j, (M.obj j).KanComplex}
    (f : E ⟶ M) (hf : ∀ j, HasSimplicialHomotopyInverse (f.app j)) :
    kanDiagram E hE ≅ kanDiagram M hM := by
  let F := kanDiagramMap (hE := hE) (hM := hM) f
  let : ∀ j, IsIso (F.app j) := fun j ↦
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 (hf j)
  exact @asIso _ _ _ _ F (NatIso.isIso_of_isIso_app F)


private def kanDiagramIso {E M : J ⥤ SSet.{u}} {hE : ∀ j, (E.obj j).KanComplex}
    {hM : ∀ j, (M.obj j).KanComplex} (f : E ≅ M) : kanDiagram E hE ≅ kanDiagram M hM where
  hom := kanDiagramMap f.hom
  inv := kanDiagramMap f.inv
  hom_inv_id := by
    apply NatTrans.ext
    funext j
    change classOf (X := ⟨E.obj j, hE j⟩) (Y := ⟨M.obj j, hM j⟩) (f.hom.app j) ≫
      classOf (X := ⟨M.obj j, hM j⟩) (Y := ⟨E.obj j, hE j⟩) (f.inv.app j) = 𝟙 _
    rw [← classOf_comp, Iso.hom_inv_id_app, classOf_id]
  inv_hom_id := by
    apply NatTrans.ext
    funext j
    change classOf (X := ⟨M.obj j, hM j⟩) (Y := ⟨E.obj j, hE j⟩) (f.inv.app j) ≫
      classOf (X := ⟨E.obj j, hE j⟩) (Y := ⟨M.obj j, hM j⟩) (f.hom.app j) = 𝟙 _
    rw [← classOf_comp, Iso.inv_hom_id_app, classOf_id]

private theorem fibration_pullbackFst_app {E T S : J ⥤ SSet.{u}} (p : E ⟶ S) (q : T ⟶ S)
    (j : J) [Fibration (q.app j)] : Fibration ((pullback.fst p q).app j) := by
  let i := pullbackObjIso p q j
  let : Fibration (pullback.fst (p.app j) (q.app j)) :=
    kanFibration_pullback_fst (p.app j) (q.app j)
  rw [← pullbackObjIso_hom_comp_fst]
  infer_instance

private theorem fibration_pullbackSnd_app {E T S : J ⥤ SSet.{u}} (p : E ⟶ S) (q : T ⟶ S)
    (j : J) [Fibration (p.app j)] : Fibration ((pullback.snd p q).app j) := by
  let : Fibration (pullback.snd (p.app j) (q.app j)) :=
    kanFibration_pullback_snd (p.app j) (q.app j)
  rw [← pullbackObjIso_hom_comp_snd]
  infer_instance

private theorem kanComplex_pullback_app {E T S : J ⥤ SSet.{u}} (p : E ⟶ S) (q : T ⟶ S)
    (j : J) [Fibration (p.app j)] [(T.obj j).KanComplex] :
    ((pullback p q).obj j).KanComplex := by
  let : Fibration ((pullback.snd p q).app j) := fibration_pullbackSnd_app p q j
  exact isFibrant_of_fibration ((pullback.snd p q).app j)

/-- The diagram of strict based path fibers is pointwise Kan when the given
pointed diagram is pointwise Kan. -/
theorem basedLoopDiagram_kanComplex (E : J ⥤ Under (Δ[0] : SSet.{u})) (j : J)
    [(E.obj j).right.KanComplex] : ((basedLoopDiagram E).obj j).KanComplex := by
  let : Fibration ((pathTarget E).app j) :=
    pullback_fibration_of_fixedSourceTarget (SSet.yonedaEquiv (E.obj j).hom)
  let : ((pointDiagram J).obj j).KanComplex := kanComplex_standardPoint
  exact kanComplex_pullback_app (pathTarget E) (diagramPoint E) j

private def pullbackMapOver {E F S T : J ⥤ SSet.{u}} {p : E ⟶ S} {q : F ⟶ S}
    (m : E ⟶ F) (h : m ≫ q = p) (t : T ⟶ S) : pullback p t ⟶ pullback q t :=
  pullback.lift (pullback.fst p t ≫ m) (pullback.snd p t) (by
    rw [Category.assoc, h, pullback.condition])

private theorem pullbackMapOver_app {E F S T : J ⥤ SSet.{u}} {p : E ⟶ S} {q : F ⟶ S}
    (m : E ⟶ F) (h : m ≫ q = p) (t : T ⟶ S) (j : J) :
    (pullbackMapOver m h t).app j ≫ (pullbackObjIso q t j).hom =
      (pullbackObjIso p t j).hom ≫
      pullback.lift (f := q.app j) (g := t.app j)
        (pullback.fst (p.app j) (t.app j) ≫ m.app j) (pullback.snd (p.app j) (t.app j))
        (by
          have hj : m.app j ≫ q.app j = p.app j := congrArg (fun e : E ⟶ S ↦ e.app j) h
          rw [Category.assoc, hj, pullback.condition]) := by
  have hf := congrArg (fun e : pullback p t ⟶ F ↦ e.app j)
    (pullback.lift_fst (pullback.fst p t ≫ m) (pullback.snd p t)
      (show (pullback.fst p t ≫ m) ≫ q = pullback.snd p t ≫ t by
        rw [Category.assoc, h, pullback.condition]))
  have hg := congrArg (fun e : pullback p t ⟶ T ↦ e.app j)
    (pullback.lift_snd (pullback.fst p t ≫ m) (pullback.snd p t)
      (show (pullback.fst p t ≫ m) ≫ q = pullback.snd p t ≫ t by
        rw [Category.assoc, h, pullback.condition]))
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackObjIso_hom_comp_fst, pullback.lift_fst,
      pullbackObjIso_hom_comp_fst_assoc]
    exact hf
  · simp only [Category.assoc, pullbackObjIso_hom_comp_snd, pullback.lift_snd]
    exact hg

private theorem homotopyInverse_pullbackMapOver_app {E F S T : J ⥤ SSet.{u}}
    {p : E ⟶ S} {q : F ⟶ S} (m : E ⟶ F) (h : m ≫ q = p) (t : T ⟶ S) (j : J)
    [(S.obj j).KanComplex] [(T.obj j).KanComplex] [Fibration (p.app j)] [Fibration (q.app j)]
    (hm : HasSimplicialHomotopyInverse (m.app j)) :
    HasSimplicialHomotopyInverse ((pullbackMapOver m h t).app j) := by
  let : ((pullback p t).obj j).KanComplex := kanComplex_pullback_app p t j
  let : ((pullback q t).obj j).KanComplex := kanComplex_pullback_app q t j
  let : (E.obj j).KanComplex := isFibrant_of_fibration (p.app j)
  let : (F.obj j).KanComplex := isFibrant_of_fibration (q.app j)
  let : Fibration (pullback.snd (p.app j) (t.app j)) := kanFibration_pullback_snd (p.app j) (t.app j)
  let : Fibration (pullback.snd (q.app j) (t.app j)) := kanFibration_pullback_snd (q.app j) (t.app j)
  let : (pullback (p.app j) (t.app j)).KanComplex :=
    isFibrant_of_fibration (pullback.snd (p.app j) (t.app j))
  let : (pullback (q.app j) (t.app j)).KanComplex :=
    isFibrant_of_fibration (pullback.snd (q.app j) (t.app j))
  have hj : m.app j ≫ q.app j = p.app j := congrArg (fun e : E ⟶ S ↦ e.app j) h
  let g := pullback.lift (f := q.app j) (g := t.app j)
    (pullback.fst (p.app j) (t.app j) ≫ m.app j) (pullback.snd (p.app j) (t.app j))
    (by rw [Category.assoc, hj, pullback.condition])
  let i := pullbackObjIso p t j
  let k := pullbackObjIso q t j
  have he : g ≫ k.inv = i.inv ≫ (pullbackMapOver m h t).app j := by
    apply (cancel_mono k.hom).1
    rw [Category.assoc, k.inv_hom_id, Category.comp_id, Category.assoc,
      pullbackMapOver_app, ← Category.assoc]
    exact (i.inv_hom_id_assoc g).symm
  exact hasSimplicialHomotopyInverse_of_iso_square g _ i.inv k.inv he
    (hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations (m.app j) hj (t.app j) hm)


private theorem homotopyInverse_pullbackSnd_app {E F S : J ⥤ SSet.{u}}
    (p : E ⟶ S) (q : F ⟶ S) (j : J)
    [(E.obj j).KanComplex] [(F.obj j).KanComplex] [(S.obj j).KanComplex] [Fibration (q.app j)]
    (hp : HasSimplicialHomotopyInverse (p.app j)) :
    HasSimplicialHomotopyInverse ((pullback.snd p q).app j) := by
  let i := pullbackObjIso p q j
  let : Fibration ((pullback.fst p q).app j) := fibration_pullbackFst_app p q j
  let : ((pullback p q).obj j).KanComplex := isFibrant_of_fibration ((pullback.fst p q).app j)
  let : Fibration (pullback.fst (p.app j) (q.app j)) := kanFibration_pullback_fst (p.app j) (q.app j)
  let : (pullback (p.app j) (q.app j)).KanComplex :=
    isFibrant_of_fibration (pullback.fst (p.app j) (q.app j))
  exact hasSimplicialHomotopyInverse_of_iso_square _ _ i.inv (𝟙 _)
    (by rw [Category.comp_id, pullbackObjIso_inv_comp_snd])
    (hasSimplicialHomotopyInverse_pullback_snd_of_fibration (p.app j) (q.app j) hp)

private theorem pathTotal_kanComplex (E : J ⥤ Under (Δ[0] : SSet.{u})) (j : J)
    [(E.obj j).right.KanComplex] : ((E ⋙ fixedSourceArrowsFunctor).obj j).KanComplex := by
  let : ((underlying E).obj j).KanComplex := ‹(E.obj j).right.KanComplex›
  let : Fibration ((pathTarget E).app j) :=
    pullback_fibration_of_fixedSourceTarget (SSet.yonedaEquiv (E.obj j).hom)
  exact isFibrant_of_fibration ((pathTarget E).app j)

private theorem pathTotal_terminal_homotopyInverse (E : J ⥤ Under (Δ[0] : SSet.{u})) (j : J)
    [(E.obj j).right.KanComplex] :
    HasSimplicialHomotopyInverse (terminal.from ((E ⋙ fixedSourceArrowsFunctor).obj j)) :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_monomorphisms_fixedSourceArrows_terminal (SSet.yonedaEquiv (E.obj j).hom))

/-- The diagram of repeated pullbacks of the underlying fibration maps. -/
def repeatedPullbackDiagram {E M : J ⥤ Under (Δ[0] : SSet.{u})} (p : E ⟶ M) : J ⥤ SSet.{u} :=
  let p₀ := whiskerRight p (Under.forget (Δ[0] : SSet.{u}))
  pullback p₀ p₀

/-- Evaluation identifies the repeated pullback diagram with the pullback
of the actual two fibration components. -/
def repeatedPullbackDiagramObjIso {E M : J ⥤ Under (Δ[0] : SSet.{u})} (p : E ⟶ M) (j : J) :
    (repeatedPullbackDiagram p).obj j ≅ pullback (p.app j).right (p.app j).right :=
  let p₀ := whiskerRight p (Under.forget (Δ[0] : SSet.{u}))
  pullbackObjIso p₀ p₀ j

/-- The repeated pullback diagram of a pointwise Kan fibration over a pointwise
Kan diagram is pointwise Kan. -/
theorem repeatedPullbackDiagram_kanComplex {E M : J ⥤ Under (Δ[0] : SSet.{u})}
    (p : E ⟶ M) (j : J) [(M.obj j).right.KanComplex] [Fibration ((p.app j).right)] :
    ((repeatedPullbackDiagram p).obj j).KanComplex := by
  let p₀ := whiskerRight p (Under.forget (Δ[0] : SSet.{u}))
  let : ((underlying M).obj j).KanComplex := ‹(M.obj j).right.KanComplex›
  let : Fibration (p₀.app j) := ‹Fibration ((p.app j).right)›
  let : ((underlying E).obj j).KanComplex := isFibrant_of_fibration (p₀.app j)
  exact kanComplex_pullback_app p₀ p₀ j

private theorem repeatedPullbackDiagramKan {E M : J ⥤ Under (Δ[0] : SSet.{u})} (p : E ⟶ M)
    (hM : ∀ j, (M.obj j).right.KanComplex) (hp : ∀ j, Fibration ((p.app j).right)) :
    ∀ j, ((repeatedPullbackDiagram p).obj j).KanComplex :=
  fun j ↦ @repeatedPullbackDiagram_kanComplex _ _ E M p j (hM j) (hp j)

private theorem basedLoopDiagramKan (E : J ⥤ Under (Δ[0] : SSet.{u}))
    (hE : ∀ j, (E.obj j).right.KanComplex) : ∀ j, ((basedLoopDiagram E).obj j).KanComplex :=
  fun j ↦ @basedLoopDiagram_kanComplex _ _ E j (hE j)

/-- The repeated pullback of a diagram of pointed Kan fibrations with
contractible total complexes is naturally isomorphic in the Kan homotopy
category to the strict based loop diagram of the base. -/
def repeatedPullbackDiagramIsoBasedLoop {E M : J ⥤ Under (Δ[0] : SSet.{u})}
    (p : E ⟶ M) (hM : ∀ j, (M.obj j).right.KanComplex)
    (hp : ∀ j, Fibration ((p.app j).right))
    (hE : ∀ j, (monomorphisms SSet.{u}).rlp (terminal.from (E.obj j).right)) :
    kanDiagram (repeatedPullbackDiagram p)
        (fun j ↦ @repeatedPullbackDiagram_kanComplex _ _ E M p j (hM j) (hp j)) ≅
      kanDiagram (basedLoopDiagram M) (fun j ↦ @basedLoopDiagram_kanComplex _ _ M j (hM j)) := by
  let p₀ := whiskerRight p (Under.forget (Δ[0] : SSet.{u}))
  let a := diagramPoint E
  let b := diagramPoint M
  let q := pathTarget E
  let r := pathTarget M
  let m := whiskerRight p fixedSourceArrowsFunctor
  let P := pullback p₀ p₀
  let I := pullback a (pullback.fst p₀ p₀)
  let B := pullback p₀ b
  let D := pullback (q ≫ p₀) b
  let L := pullback r b
  let : ∀ j, Fibration (p₀.app j) := hp
  let : ∀ j, ((underlying M).obj j).KanComplex := hM
  let : ∀ j, ((underlying E).obj j).KanComplex := fun j ↦ isFibrant_of_fibration (p₀.app j)
  let : ∀ j, ((pointDiagram J).obj j).KanComplex := fun _ ↦ kanComplex_standardPoint
  let : ∀ j, Fibration (q.app j) := fun j ↦ pullback_fibration_of_fixedSourceTarget _
  let : ∀ j, Fibration (r.app j) := fun j ↦ pullback_fibration_of_fixedSourceTarget _
  let : ∀ j, Fibration ((q ≫ p₀).app j) := fun j ↦ by
    change Fibration (q.app j ≫ p₀.app j)
    infer_instance
  let : ∀ j, Fibration ((pullback.fst p₀ p₀).app j) := fun j ↦ fibration_pullbackFst_app p₀ p₀ j
  let hP : ∀ j, (P.obj j).KanComplex := repeatedPullbackDiagramKan p hM hp
  let : ∀ j, (P.obj j).KanComplex := hP
  let : ∀ j, (E.obj j).right.KanComplex := fun j ↦
    show ((underlying E).obj j).KanComplex from inferInstance
  let : ∀ j, (M.obj j).right.KanComplex := hM
  let hI : ∀ j, (I.obj j).KanComplex := fun j ↦ by
    let : Fibration ((pullback.fst a (pullback.fst p₀ p₀)).app j) :=
      fibration_pullbackFst_app a (pullback.fst p₀ p₀) j
    exact isFibrant_of_fibration ((pullback.fst a (pullback.fst p₀ p₀)).app j)
  let hB : ∀ j, (B.obj j).KanComplex := fun j ↦ kanComplex_pullback_app p₀ b j
  let hD : ∀ j, (D.obj j).KanComplex := fun j ↦ kanComplex_pullback_app (q ≫ p₀) b j
  let hL := basedLoopDiagramKan M hM
  have hA (j : J) : HasSimplicialHomotopyInverse (a.app j) := by
    rw [show a.app j = SSet.const (SSet.yonedaEquiv (E.obj j).hom) from pointHom_eq_const (E.obj j)]
    exact homotopyInverse_of_terminal_point _
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (hE j))
  let Past : I ≅ B :=
    pullbackRightPullbackFstIso p₀ p₀ a ≪≫ pullback.congrHom (pointMap p) rfl ≪≫ pullbackSymmetry _ _
  let V : I ⟶ P := pullback.snd a (pullback.fst p₀ p₀)
  have hV (j : J) : HasSimplicialHomotopyInverse (V.app j) :=
    homotopyInverse_pullbackSnd_app a (pullback.fst p₀ p₀) j (hA j)
  have hQ (j : J) : HasSimplicialHomotopyInverse (q.app j) := by
    let : ((E ⋙ fixedSourceArrowsFunctor).obj j).KanComplex := pathTotal_kanComplex E j
    exact homotopyInverse_of_terminal_comparison _ (pathTotal_terminal_homotopyInverse E j)
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (hE j))
  have hM' (j : J) : HasSimplicialHomotopyInverse (m.app j) := by
    let : ((E ⋙ fixedSourceArrowsFunctor).obj j).KanComplex := pathTotal_kanComplex E j
    let : ((M ⋙ fixedSourceArrowsFunctor).obj j).KanComplex := pathTotal_kanComplex M j
    exact homotopyInverse_of_terminal_comparison _ (pathTotal_terminal_homotopyInverse E j)
      (pathTotal_terminal_homotopyInverse M j)
  let w : m ≫ r = q ≫ p₀ := pathTarget_naturality p
  exact (isoOfPointwiseHomotopyInverses (hE := hI) (hM := hP) V hV).symm ≪≫
    kanDiagramIso (hE := hI) (hM := hB) Past ≪≫
    (isoOfPointwiseHomotopyInverses (hE := hD) (hM := hB)
      (pullbackMapOver q rfl b) (fun j ↦ homotopyInverse_pullbackMapOver_app q rfl b j (hQ j))).symm ≪≫
    isoOfPointwiseHomotopyInverses (hE := hD) (hM := hL)
      (pullbackMapOver m w b) (fun j ↦ homotopyInverse_pullbackMapOver_app m w b j (hM' j))


private theorem hasSimplicialHomotopyInverse_of_comp_right {A B C : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] (f : A ⟶ B) (g : B ⟶ C)
    (h : HasSimplicialHomotopyInverse (f ≫ g)) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse f := by
  let A₁ : KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let B₁ : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  let C₁ : KanHomotopyCategory.{u} := ⟨C, inferInstance⟩
  let f₁ := classOf (X := A₁) (Y := B₁) f
  let g₁ := classOf (X := B₁) (Y := C₁) g
  let : IsIso g₁ := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hg
  let : IsIso (f₁ ≫ g₁) := (isIso_classOf_iff_hasSimplicialHomotopyInverse
    (X := A₁) (Y := C₁) _).2 h
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 (IsIso.of_isIso_comp_right f₁ g₁)

/-- A pointwise simplicial homotopy equivalence of pointed Kan diagrams
induces a natural isomorphism between their strict based loop diagrams in the
Kan homotopy category. -/
def basedLoopDiagramIsoOfPointwiseHomotopyInverses {M N : J ⥤ Under (Δ[0] : SSet.{u})}
    (f : M ⟶ N) (hM : ∀ j, (M.obj j).right.KanComplex) (hN : ∀ j, (N.obj j).right.KanComplex)
    (hf : ∀ j, HasSimplicialHomotopyInverse (f.app j).right) :
    kanDiagram (basedLoopDiagram M) (fun j ↦ @basedLoopDiagram_kanComplex _ _ M j (hM j)) ≅
      kanDiagram (basedLoopDiagram N) (fun j ↦ @basedLoopDiagram_kanComplex _ _ N j (hN j)) := by
  let f₀ := whiskerRight f (Under.forget (Δ[0] : SSet.{u}))
  let q := pathTarget M
  let r := pathTarget N
  let a := diagramPoint M
  let b := diagramPoint N
  let k := whiskerRight f fixedSourceArrowsFunctor
  let R := pullback f₀ r
  let r₀ : R ⟶ underlying M := pullback.fst f₀ r
  let r₁ : R ⟶ N ⋙ fixedSourceArrowsFunctor := pullback.snd f₀ r
  let P := pullback r₀ a
  let hcomm : k ≫ r = q ≫ f₀ := pathTarget_naturality f
  let g : M ⋙ fixedSourceArrowsFunctor ⟶ R := pullback.lift q k hcomm.symm
  let hg₀ : g ≫ r₀ = q := pullback.lift_fst _ _ _
  let hg₁ : g ≫ r₁ = k := pullback.lift_snd _ _ _
  let : ∀ j, ((underlying M).obj j).KanComplex := hM
  let : ∀ j, ((underlying N).obj j).KanComplex := hN
  let : ∀ j, Fibration (q.app j) := fun j ↦ pullback_fibration_of_fixedSourceTarget _
  let : ∀ j, Fibration (r.app j) := fun j ↦ pullback_fibration_of_fixedSourceTarget _
  let : ∀ j, Fibration (r₀.app j) := fun j ↦ fibration_pullbackFst_app f₀ r j
  let : ∀ j, ((pointDiagram J).obj j).KanComplex := fun _ ↦ kanComplex_standardPoint
  let : ∀ j, ((M ⋙ fixedSourceArrowsFunctor).obj j).KanComplex := fun j ↦ pathTotal_kanComplex M j
  let : ∀ j, ((N ⋙ fixedSourceArrowsFunctor).obj j).KanComplex := fun j ↦ pathTotal_kanComplex N j
  let : ∀ j, (R.obj j).KanComplex := fun j ↦ isFibrant_of_fibration (r₀.app j)
  have hR (j : J) : HasSimplicialHomotopyInverse (r₁.app j) :=
    homotopyInverse_pullbackSnd_app f₀ r j (hf j)
  have hK (j : J) : HasSimplicialHomotopyInverse (k.app j) :=
    homotopyInverse_of_terminal_comparison _ (pathTotal_terminal_homotopyInverse M j)
      (pathTotal_terminal_homotopyInverse N j)
  have hG (j : J) : HasSimplicialHomotopyInverse (g.app j) := by
    apply hasSimplicialHomotopyInverse_of_comp_right (g.app j) (r₁.app j) _ (hR j)
    have h : g.app j ≫ r₁.app j = k.app j := congrArg (fun z ↦ z.app j) hg₁
    rw [h]
    exact hK j
  let hP : ∀ j, (P.obj j).KanComplex := fun j ↦ kanComplex_pullback_app r₀ a j
  let Past : P ≅ basedLoopDiagram N :=
    pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso f₀ r a ≪≫
      pullback.congrHom (pointMap f) rfl ≪≫ pullbackSymmetry _ _
  exact isoOfPointwiseHomotopyInverses (hE := basedLoopDiagramKan M hM) (hM := hP)
    (pullbackMapOver g hg₀ a) (fun j ↦ homotopyInverse_pullbackMapOver_app g hg₀ a j (hG j)) ≪≫
      kanDiagramIso (hE := hP) (hM := basedLoopDiagramKan N hN) Past

/-- The common based-loop comparison for a pointed diagram of contractible
representable total spaces and a pointed comparison to a common Kan model. -/
def repeatedPullbackDiagramIsoCommonBasedLoop {E M N : J ⥤ Under (Δ[0] : SSet.{u})}
    (p : E ⟶ M) (f : M ⟶ N) (hM : ∀ j, (M.obj j).right.KanComplex)
    (hN : ∀ j, (N.obj j).right.KanComplex) (hp : ∀ j, Fibration ((p.app j).right))
    (hE : ∀ j, (monomorphisms SSet.{u}).rlp (terminal.from (E.obj j).right))
    (hf : ∀ j, HasSimplicialHomotopyInverse (f.app j).right) :
    kanDiagram (repeatedPullbackDiagram p)
        (fun j ↦ @repeatedPullbackDiagram_kanComplex _ _ E M p j (hM j) (hp j)) ≅
      kanDiagram (basedLoopDiagram N) (fun j ↦ @basedLoopDiagram_kanComplex _ _ N j (hN j)) :=
  repeatedPullbackDiagramIsoBasedLoop p hM hp hE ≪≫
    basedLoopDiagramIsoOfPointwiseHomotopyInverses f hM hN hf


/-- Two diagrams represented by repeated contractible Kan pullbacks are
naturally isomorphic in the Kan homotopy category through a common pointed
mapping-space diagram. The input representable comparison maps may be any
natural transformations whose components are simplicial homotopy equivalences. -/
def representedMappingDiagramsIsoOfCommonBasedLoop
    {E₁ E₂ M₁ M₂ N : J ⥤ Under (Δ[0] : SSet.{u})}
    (p₁ : E₁ ⟶ M₁) (p₂ : E₂ ⟶ M₂) (f₁ : M₁ ⟶ N) (f₂ : M₂ ⟶ N)
    (hM₁ : ∀ j, (M₁.obj j).right.KanComplex) (hM₂ : ∀ j, (M₂.obj j).right.KanComplex)
    (hN : ∀ j, (N.obj j).right.KanComplex)
    (hp₁ : ∀ j, Fibration ((p₁.app j).right)) (hp₂ : ∀ j, Fibration ((p₂.app j).right))
    (hE₁ : ∀ j, (monomorphisms SSet.{u}).rlp (terminal.from (E₁.obj j).right))
    (hE₂ : ∀ j, (monomorphisms SSet.{u}).rlp (terminal.from (E₂.obj j).right))
    (hf₁ : ∀ j, HasSimplicialHomotopyInverse (f₁.app j).right)
    (hf₂ : ∀ j, HasSimplicialHomotopyInverse (f₂.app j).right)
    {L R : J ⥤ SSet.{u}} (hL : ∀ j, (L.obj j).KanComplex) (hR : ∀ j, (R.obj j).KanComplex)
    (l : L ⟶ repeatedPullbackDiagram p₁) (r : R ⟶ repeatedPullbackDiagram p₂)
    (hl : ∀ j, HasSimplicialHomotopyInverse (l.app j))
    (hr : ∀ j, HasSimplicialHomotopyInverse (r.app j)) :
    kanDiagram L hL ≅ kanDiagram R hR :=
  isoOfPointwiseHomotopyInverses (hE := hL) (hM := repeatedPullbackDiagramKan p₁ hM₁ hp₁) l hl ≪≫
    repeatedPullbackDiagramIsoCommonBasedLoop p₁ f₁ hM₁ hN hp₁ hE₁ hf₁ ≪≫
    (repeatedPullbackDiagramIsoCommonBasedLoop p₂ f₂ hM₂ hN hp₂ hE₂ hf₂).symm ≪≫
    (isoOfPointwiseHomotopyInverses (hE := hR) (hM := repeatedPullbackDiagramKan p₂ hM₂ hp₂) r hr).symm

end

end LeanFormalizations.Quasicategories
