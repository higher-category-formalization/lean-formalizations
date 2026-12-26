module

public import LeanFormalizations.Topology.RelativeCubeClassUniqueness
public import LeanFormalizations.Topology.RelativeCubeClassGroup

/-!
# The based class of a full-boundary cube

For a simply connected embedded subspace, normalization of a full-boundary
cube gives a unique class in the based relative homotopy set. The class of a
cube contained in the subspace is the distinguished point.
-/

public section

noncomputable section

open Set
open scoped Topology unitInterval

universe u

namespace RelGenLoop

variable {X : BasedTopPair.{u}} {n : ℕ}

/-- The unlifted singular cube determined by a based relative representative. -/
@[expose] def toSingularCube (p : RelGenLoop (Fin n) X) : C(I^Fin (n + 1), X.pair.fst) :=
  p.val.comp ⟨Cube.split n, (Cube.split n).continuous⟩

@[simp]
theorem toSingularCube_apply (p : RelGenLoop (Fin n) X) (z : I^Fin (n + 1)) :
    toSingularCube p z = p (z 0, Fin.tail z) := by
  change p (Cube.split n z) = _
  rw [Cube.split_apply]

/-- The unlifted cube has image in the embedded subspace on every boundary face. -/
theorem mapsTo_toSingularCube (p : RelGenLoop (Fin n) X) :
    MapsTo (toSingularCube p) (Cube.boundary (Fin (n + 1))) (range X.pair.map) := by
  intro z hz
  rw [toSingularCube_apply]
  exact apply_mem_range_of_mem_fullBoundary p hz

private theorem homotopic_of_singularCube_homotopic [SimplyConnectedSpace X.pair.snd]
    {p q : RelGenLoop (Fin n) X}
    (h : (toSingularCube p).HomotopicWith (toSingularCube q)
      fun f ↦ MapsTo f (Cube.boundary (Fin (n + 1))) (range X.pair.map)) :
    Homotopic p q := by
  obtain ⟨H⟩ := h
  let e := Cube.split n
  refine homotopic_of_fullBoundary_homotopic ⟨{
    toFun := fun z ↦ H (z.1, e.symm z.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
    map_zero_left := fun w ↦ (H.apply_zero _).trans ?_
    map_one_left := fun w ↦ (H.apply_one _).trans ?_
    prop' := fun t w hw ↦ H.prop t ?_ }⟩
  · change p (e (e.symm w)) = p w
    rw [e.apply_symm_apply]
  · change q (e (e.symm w)) = q w
    rw [e.apply_symm_apply]
  · apply (Cube.split_mem_productBoundary _).1
    rwa [e.apply_symm_apply]

end RelGenLoop

namespace Cube

variable {X : BasedTopPair.{u}} {n : ℕ} [SimplyConnectedSpace X.pair.snd]

private theorem exists_based_singularCube (c : C(I^Fin (n + 1), X.pair.fst))
    (hc : MapsTo c (Cube.boundary (Fin (n + 1))) (range X.pair.map)) :
    ∃ p : RelGenLoop (Fin n) X, c.HomotopicWith (RelGenLoop.toSingularCube p)
      fun f ↦ MapsTo f (Cube.boundary (Fin (n + 1))) (range X.pair.map) :=
  Cube.exists_homotopicWith_relGenLoop c hc

/-- The actual based relative class of a cube whose full boundary maps into the subspace. -/
def fullBoundaryClass (c : C(I^Fin (n + 1), X.pair.fst))
    (hc : MapsTo c (Cube.boundary (Fin (n + 1))) (range X.pair.map)) :
    RelHomotopySet (Fin n) X :=
  RelHomotopySet.mk (exists_based_singularCube c hc).choose

/-- The normalized class is computed by any based representative homotopic through maps of pairs. -/
theorem fullBoundaryClass_eq_mk {c : C(I^Fin (n + 1), X.pair.fst)}
    (hc : MapsTo c (Cube.boundary (Fin (n + 1))) (range X.pair.map)) {p : RelGenLoop (Fin n) X}
    (h : c.HomotopicWith (RelGenLoop.toSingularCube p)
      fun f ↦ MapsTo f (Cube.boundary (Fin (n + 1))) (range X.pair.map)) :
    fullBoundaryClass c hc = RelHomotopySet.mk p := by
  apply RelHomotopySet.mk_eq_mk.2
  exact RelGenLoop.homotopic_of_singularCube_homotopic ((exists_based_singularCube c hc).choose_spec.symm.trans h)

@[simp]
theorem fullBoundaryClass_toSingularCube (p : RelGenLoop (Fin n) X) :
    fullBoundaryClass (RelGenLoop.toSingularCube p) (RelGenLoop.mapsTo_toSingularCube p) = RelHomotopySet.mk p :=
  fullBoundaryClass_eq_mk _ (.refl _ (RelGenLoop.mapsTo_toSingularCube p))

/-- The class of a full-boundary cube is invariant under homotopies through maps of pairs. -/
theorem fullBoundaryClass_congr {c c' : C(I^Fin (n + 1), X.pair.fst)}
    (hc : MapsTo c (Cube.boundary (Fin (n + 1))) (range X.pair.map))
    (hc' : MapsTo c' (Cube.boundary (Fin (n + 1))) (range X.pair.map))
    (h : c.HomotopicWith c' fun f ↦ MapsTo f (Cube.boundary (Fin (n + 1))) (range X.pair.map)) :
    fullBoundaryClass c hc = fullBoundaryClass c' hc' :=
  fullBoundaryClass_eq_mk hc (h.trans (exists_based_singularCube c' hc').choose_spec)

/-- A cube contained in the subspace has the distinguished relative class. -/
theorem fullBoundaryClass_eq_default_of_range_subset {c : C(I^Fin (n + 1), X.pair.fst)}
    (hc : range c ⊆ range X.pair.map) :
    fullBoundaryClass c (fun _ _ ↦ hc (mem_range_self _)) = default := by
  let apex : I^Fin (n + 1) := fun _ ↦ 0
  obtain ⟨a, ha⟩ := hc (mem_range_self apex)
  obtain ⟨γ⟩ := PathConnectedSpace.joined a X.basepoint
  let g : C(I^Fin (n + 1), X.pair.fst) := ContinuousMap.const _ (c apex)
  let K : c.HomotopyWith g (fun f ↦ MapsTo f (Cube.boundary (Fin (n + 1))) (range X.pair.map)) :=
    { toFun := fun r ↦ c (fun j ↦ Icc.convexComb (r.2 j) (apex j) r.1)
      continuous_toFun := c.continuous.comp (continuous_pi fun j ↦ by fun_prop)
      map_zero_left := fun z ↦ congrArg c (funext fun j ↦ Icc.convexComb_zero (z j) (apex j))
      map_one_left := fun z ↦ congrArg c (funext fun j ↦ Icc.convexComb_one (z j) (apex j))
      prop' := fun _ _ _ ↦ hc (mem_range_self _) }
  let L : g.HomotopyWith (RelGenLoop.toSingularCube (RelGenLoop.const (N := Fin n) (X := X)))
      (fun f ↦ MapsTo f (Cube.boundary (Fin (n + 1))) (range X.pair.map)) :=
    { toFun := fun r ↦ X.pair.map (γ r.1)
      continuous_toFun := X.pair.map.hom.continuous.comp (γ.continuous.comp continuous_fst)
      map_zero_left := fun _ ↦ (congrArg X.pair.map γ.source).trans ha
      map_one_left := fun z ↦ (congrArg X.pair.map γ.target).trans (by simp)
      prop' := fun _ _ _ ↦ mem_range_self _ }
  exact fullBoundaryClass_eq_mk _ ⟨K.trans L⟩

end Cube
