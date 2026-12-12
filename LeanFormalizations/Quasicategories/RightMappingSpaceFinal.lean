module

public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.RightMappingSpaces
public import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Right mapping simplicial sets at initial and final vertices

A map of a boundary into the right mapping simplicial set extends by
adding the source simplex to its join with the target point. This gives
an ambient boundary diagram to which the initial or final vertex condition applies.
The terminal map of the right mapping simplicial set consequently lifts
against the generating boundary inclusions. The same boundary construction
with an arbitrary base simplex gives lifting for the projection from
the overcategory at a final vertex. Conversely, lifting for this projection
recovers the boundary condition for any simplicial set. See Lurie, *Higher Topos
Theory*, [Definition 1.2.12.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=63),
Proposition 1.2.12.4 and Remark 1.2.12.6, and Cnossen, *Stable Homotopy Theory
and Higher Algebra*, Definition 1.7.7.
-/

public section

open CategoryTheory Limits Opposite MorphismProperty
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem suffixPointJoin_lastVertex (n : ℕ) :
    simplicialJoinInr (Δ[n + 1] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso (n + 1) 0).hom =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last (n + 2))) := by
  rw [simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro k
  change ((AugmentedSimplexCategory.inr' ⦋n + 1⦌ ⦋0⦌).toOrderHom) k = Fin.last (n + 2)
  rw [AugmentedSimplexCategory.inr'_eval]
  apply Fin.ext
  simp

private theorem suffixPointJoinBoundary_lastVertex (n : ℕ) :
    simplicialJoinInr (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫ suffixPointJoinBoundaryToBoundary n =
      SSet.const (boundaryLastVertex (n + 1)) := by
  apply (cancel_mono (SSet.boundary (n + 2)).ι).1
  rw [Category.assoc, suffixPointJoinBoundaryToBoundary_ι, ← Category.assoc,
    simplicialJoinInr_naturality, Category.id_comp, suffixPointJoin_lastVertex, SSet.const_comp]
  rfl

private theorem suffixPointJoinBoundary_firstVertex (n : ℕ) :
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (n + 2))) : Δ[0] ⟶ Δ[n + 1]) ≫
      suffixPointJoinBaseToBoundary.{u} n = SSet.const (boundaryFirstVertex (n + 1)) := by
  apply (cancel_mono (SSet.boundary (n + 2)).ι).1
  rw [Category.assoc, suffixPointJoinBaseToBoundary_ι, SSet.const_comp, SSet.const_comp]
  apply congrArg SSet.const
  apply SSet.stdSimplex.obj₀Equiv.injective
  change (Fin.last (n + 2)).succAbove 0 = 0
  rw [Fin.succAbove_last]
  rfl

private theorem extendSuffixPointBoundary {X : SSet.{u}} (n : ℕ)
    (f : simplicialJoin (∂Δ[n + 1] : SSet.{u}) Δ[0] ⟶ X) (b : (Δ[n + 1] : SSet.{u}) ⟶ X)
    (y : X _⦋0⦌) (hy : simplicialJoinInr (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫ f = SSet.const y)
    (agree : simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫ f = (SSet.boundary (n + 1)).ι ≫ b)
    (extend : ∀ (s : (∂Δ[n + 2] : SSet.{u}) ⟶ X),
      s.app (op ⦋0⦌) (boundaryFirstVertex (n + 1)) =
        b.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) →
      s.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y →
      ∃ fill : (Δ[n + 2] : SSet.{u}) ⟶ X, (SSet.boundary (n + 2)).ι ≫ fill = s) :
    ∃ g : simplicialJoin (Δ[n + 1] : SSet.{u}) Δ[0] ⟶ X,
      simplicialJoinBifunctor.map ((SSet.boundary (n + 1)).ι ×ₘ 𝟙 Δ[0]) ≫ g = f ∧
      simplicialJoinInl (Δ[n + 1] : SSet.{u}) Δ[0] ≫ g = b ∧
      simplicialJoinInr (Δ[n + 1] : SSet.{u}) Δ[0] ≫ g = SSet.const y := by
  let H := (∂Δ[n + 1] : SSet.{u})
  let D := (Δ[n + 1] : SSet.{u})
  let P := (Δ[0] : SSet.{u})
  let ι : H ⟶ D := (SSet.boundary (n + 1)).ι
  let e := simplicialJoinStdIso.{u} (n + 1) 0
  let p := suffixPointJoinBoundary_isPushout.{u} n
  let s := p.desc f b agree
  have hLast : s.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]
    rw [← suffixPointJoinBoundary_lastVertex, Category.assoc, p.inl_desc]
    exact hy
  have hFirst : s.app (op ⦋0⦌) (boundaryFirstVertex (n + 1)) =
      b.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
      SSet.yonedaEquiv_symm_zero, ← suffixPointJoinBoundary_firstVertex, Category.assoc, p.inr_desc]
  obtain ⟨fill, hfill⟩ := extend s hFirst hLast
  have baseFill : simplicialJoinInl D P ≫ (e.hom ≫ fill) = b := by
    rw [← Category.assoc, suffixPointJoinStdIso_base, ← suffixPointJoinBaseToBoundary_ι n,
      Category.assoc, hfill]
    exact p.inr_desc _ _ _
  have joinFill : simplicialJoinBifunctor.map (ι ×ₘ 𝟙 P) ≫ (e.hom ≫ fill) = f := by
    rw [← Category.assoc]
    change (_ ≫ _) ≫ fill = _
    rw [← suffixPointJoinBoundaryToBoundary_ι n, Category.assoc, hfill]
    exact p.inl_desc _ _ _
  have targetFill : simplicialJoinInr D P ≫ (e.hom ≫ fill) = SSet.const y := by
    have h := simplicialJoinInr_naturality ι (𝟙 P)
    rw [Category.id_comp] at h
    rw [← h, Category.assoc, joinFill]
    exact hy
  exact ⟨e.hom ≫ fill, joinFill, baseFill, targetFill⟩

private theorem rightMappingSpace_boundaryFilling {X : SSet.{u}} (x y : X _⦋0⦌)
    (edge : ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ X.δ 0 e = y)
    (extend : ∀ (n : ℕ) (s : (∂Δ[n + 2] : SSet.{u}) ⟶ X),
      s.app (op ⦋0⦌) (boundaryFirstVertex (n + 1)) = x →
      s.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y →
      ∃ fill : (Δ[n + 2] : SSet.{u}) ⟶ X, (SSet.boundary (n + 2)).ι ≫ fill = s)
    (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) :
    ∃ g : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y, (SSet.boundary n).ι ≫ g = f := by
  cases n with
  | zero =>
    obtain ⟨e, he₁, he₀⟩ := edge
    let v := (rightMappingSpaceVertexEquiv x y).symm (SSet.Edge.mk e he₁ he₀)
    have h : CategoryTheory.Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
      rw [SSet.boundary_zero]
      exact SSet.Subcomplex.isInitialBot
    exact ⟨SSet.const v, h.hom_ext _ _⟩
  | succ n =>
    let H := (∂Δ[n + 1] : SSet.{u})
    let D := (Δ[n + 1] : SSet.{u})
    let P := (Δ[0] : SSet.{u})
    let ι : H ⟶ D := (SSet.boundary (n + 1)).ι
    let J := simplicialJoinBifunctor.map (ι ×ₘ 𝟙 P)
    let fJ := rightMappingSpaceHomEquiv H x y f
    have agree : simplicialJoinInl H P ≫ fJ.val = ι ≫ (SSet.const x : D ⟶ X) :=
      fJ.property.1.trans (SSet.comp_const ι x).symm
    obtain ⟨fill, joinFill, baseFill, targetFill⟩ :=
      extendSuffixPointBoundary n fJ.val (SSet.const x) y fJ.property.2 agree
        (fun s hFirst hLast ↦ extend n s (by simpa using hFirst) hLast)
    let gJ : { k : simplicialJoin D P ⟶ X //
        simplicialJoinInl D P ≫ k = SSet.const x ∧ simplicialJoinInr D P ≫ k = SSet.const y } :=
      ⟨fill, baseFill, targetFill⟩
    let g := (rightMappingSpaceHomEquiv D x y).symm gJ
    refine ⟨g, (rightMappingSpaceHomEquiv H x y).injective (Subtype.ext ?_)⟩
    rw [rightMappingSpaceHomEquiv_naturality]
    change J ≫ (rightMappingSpaceHomEquiv D x y g).val = fJ.val
    rw [(rightMappingSpaceHomEquiv D x y).apply_symm_apply gJ]
    exact joinFill

/-- Maps from any standard boundary into the right mapping simplicial set
toward a final vertex extend over the simplex. -/
theorem rightMappingSpace_boundaryFilling_of_isFinal {X : SSet.{u}} (x y : X _⦋0⦌)
    (hy : IsFinal X y) (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) :
    ∃ g : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y, (SSet.boundary n).ι ≫ g = f :=
  rightMappingSpace_boundaryFilling x y (hy.exists_hom x) (fun n s _ h ↦ hy (n + 1) s h) n f

/-- Maps from any standard boundary into the right mapping simplicial set
from an initial vertex extend over the simplex. -/
theorem rightMappingSpace_boundaryFilling_of_isInitial {X : SSet.{u}} (x y : X _⦋0⦌)
    (hx : IsInitial X x) (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) :
    ∃ g : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y, (SSet.boundary n).ι ≫ g = f :=
  rightMappingSpace_boundaryFilling x y (hx.exists_hom y)
    (fun n s h _ ↦ isInitial_iff_boundary.mp hx (n + 1) s h) n f

private theorem rightMappingSpace_terminal_rlp {X : SSet.{u}} (x y : X _⦋0⦌)
    (extend : ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y),
      ∃ g : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y, (SSet.boundary n).ι ≫ g = f) :
    SSet.modelCategoryQuillen.I.rlp (terminal.from (rightMappingSpace x y)) := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f k} _ ↦ ?_⟩
  obtain ⟨g, hg⟩ := extend n f
  exact CommSq.HasLift.mk' ⟨g, hg, Subsingleton.elim _ _⟩

/-- The terminal map of the right mapping simplicial set toward a final
vertex has the right lifting property against every boundary inclusion. -/
theorem rightMappingSpace_terminal_rlp_of_isFinal {X : SSet.{u}} (x y : X _⦋0⦌)
    (hy : IsFinal X y) :
    SSet.modelCategoryQuillen.I.rlp (terminal.from (rightMappingSpace x y)) :=
  rightMappingSpace_terminal_rlp x y (rightMappingSpace_boundaryFilling_of_isFinal x y hy)

/-- The terminal map of the right mapping simplicial set from an initial
vertex has the right lifting property against every boundary inclusion. -/
theorem rightMappingSpace_terminal_rlp_of_isInitial {X : SSet.{u}} (x y : X _⦋0⦌)
    (hx : IsInitial X x) :
    SSet.modelCategoryQuillen.I.rlp (terminal.from (rightMappingSpace x y)) :=
  rightMappingSpace_terminal_rlp x y (rightMappingSpace_boundaryFilling_of_isInitial x y hx)

/-- Over a final vertex the actual overcategory projection lifts against all
monomorphisms. The bottom map in a lifting square is arbitrary. -/
theorem rlp_leftJoinExtensionsProjection_of_isFinal {X : SSet.{u}} (y : X _⦋0⦌)
    (hy : IsFinal X y) :
    (monomorphisms SSet.{u}).rlp
      (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  let P := (Δ[0] : SSet.{u})
  let p : Under P := Under.mk (SSet.const y)
  let π := leftJoinExtensionsProjection p.hom
  cases n with
  | zero =>
    refine ⟨fun {a b} _ ↦ ?_⟩
    let x := SSet.yonedaEquiv b
    obtain ⟨edge, h₁, h₀⟩ := hy.exists_hom x
    let v := (rightMappingSpaceVertexEquiv x y).symm (SSet.Edge.mk edge h₁ h₀)
    let pull := SSet.yonedaEquiv.symm v
    let f := (homFiberAtVertexEquiv (T := P) π x pull)
    have h : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
      rw [SSet.boundary_zero]
      exact SSet.Subcomplex.isInitialBot
    exact CommSq.HasLift.mk' ⟨f.val, h.hom_ext _ _, f.property.trans (by
      rw [← SSet.yonedaEquiv_symm_zero x]
      exact SSet.yonedaEquiv.symm_apply_apply b)⟩
  | succ n =>
    refine ⟨fun {a b} sq ↦ ?_⟩
    let H := (∂Δ[n + 1] : SSet.{u})
    let D := (Δ[n + 1] : SSet.{u})
    let ι : H ⟶ D := (SSet.boundary (n + 1)).ι
    let adj := simplicialJoinUnderRightAdjunction P
    let aJ := (adj.homEquiv H p).symm a
    have agree : simplicialJoinInl H P ≫ aJ.right = ι ≫ b := by
      rw [← simplicialJoinUnderRight_homEquiv_projection aJ,
        show (adj.homEquiv H p) aJ = a from (adj.homEquiv H p).apply_symm_apply _]
      exact sq.w
    obtain ⟨fill, joinFill, baseFill, targetFill⟩ := extendSuffixPointBoundary n aJ.right b y
      (Under.w aJ) agree (fun s _ hv ↦ hy (n + 1) s hv)
    let gJ : (simplicialJoinUnderRight P).obj D ⟶ p := Under.homMk fill targetFill
    let g := (adj.homEquiv D p) gJ
    refine CommSq.HasLift.mk' ⟨g, ?_, ?_⟩
    · have hJ : (simplicialJoinUnderRight P).map ι ≫ gJ = aJ := by
        apply Under.UnderMorphism.ext
        exact joinFill
      exact (adj.homEquiv_naturality_left ι gJ).symm.trans
        ((congrArg (adj.homEquiv H p) hJ).trans ((adj.homEquiv H p).apply_symm_apply a))
    · exact (simplicialJoinUnderRight_homEquiv_projection gJ).trans baseFill

open SSet in
private theorem fillEdgeBoundary_of_projection {X : SSet.{u}} (y : X _⦋0⦌)
    (h : (monomorphisms SSet.{u}).rlp
      (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)))
    (f : (∂Δ[1] : SSet.{u}) ⟶ X) (hf : f.app (op ⦋0⦌) (boundaryLastVertex 0) = y) :
    ∃ g : (Δ[1] : SSet.{u}) ⟶ X, (boundary 1).ι ≫ g = f := by
  let P := (Δ[0] : SSet.{u})
  let q := leftJoinExtensionsProjection (SSet.const y : P ⟶ X)
  let x := yonedaEquiv (boundary.ι (1 : Fin 2) ≫ f)
  have h₀ : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  let sq : CommSq (h₀.to _) (boundary 0).ι q (SSet.const x) := ⟨h₀.hom_ext _ _⟩
  obtain ⟨l⟩ := ((h (boundary 0).ι inferInstance).sq_hasLift sq).exists_lift
  let v : P ⟶ rightMappingSpace x y := (homFiberAtVertexEquiv q x).symm ⟨l.l, l.fac_right⟩
  let e := rightMappingSpaceVertexEquiv x y (yonedaEquiv v)
  refine ⟨yonedaEquiv.symm e.edge, boundary.hom_ext ?_⟩
  intro j
  rw [← Category.assoc, boundary.ι_ι]
  fin_cases j
  · have last : yonedaEquiv (boundary.ι.{u} (0 : Fin 2)) = boundaryLastVertex 0 := by
      apply Subtype.ext
      change (boundary 1).ι.app (op ⦋0⦌) (yonedaEquiv (boundary.ι (0 : Fin 2))) = _
      rw [← yonedaEquiv_comp, boundary.ι_ι, stdSimplex.δ_zero_eq_const, yonedaEquiv_const]
      rfl
    change stdSimplex.δ 0 ≫ yonedaEquiv.symm e.edge = boundary.ι 0 ≫ f
    rw [e.δ_zero_yonedaEquiv_symm, ← hf, ← last, ← yonedaEquiv_comp, Equiv.symm_apply_apply]
  · change stdSimplex.δ 1 ≫ yonedaEquiv.symm e.edge = boundary.ι 1 ≫ f
    rw [e.δ_one_yonedaEquiv_symm]
    exact yonedaEquiv.symm_apply_apply _

/-- If the point-overcategory projection lifts against all monomorphisms,
every positive-dimensional boundary ending at the point extends. -/
theorem isFinal_of_rlp_leftJoinExtensionsProjection {X : SSet.{u}} (y : X _⦋0⦌)
    (h : (monomorphisms SSet.{u}).rlp
      (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))) :
    IsFinal X y := by
  intro n f hf
  cases n with
  | zero => exact fillEdgeBoundary_of_projection y h f hf
  | succ n =>
    let P := (Δ[0] : SSet.{u})
    let A := (∂Δ[n + 1] : SSet.{u})
    let D := (Δ[n + 1] : SSet.{u})
    let i := (SSet.boundary (n + 1)).ι
    let p := Under.mk (SSet.const y : P ⟶ X)
    let q := leftJoinExtensionsProjection p.hom
    let adj := simplicialJoinUnderRightAdjunction P
    let po := suffixPointJoinBoundary_isPushout.{u} n
    let d : (simplicialJoinUnderRight P).obj A ⟶ p :=
      Under.homMk (suffixPointJoinBoundaryToBoundary n ≫ f) (by
        change simplicialJoinInr A P ≫ suffixPointJoinBoundaryToBoundary n ≫ f = SSet.const y
        rw [← Category.assoc, suffixPointJoinBoundary_lastVertex, SSet.const_comp, hf])
    let b := suffixPointJoinBaseToBoundary n ≫ f
    let a := (adj.homEquiv A p) d
    have sq : CommSq a i q b := by
      constructor
      change (adj.homEquiv A p d) ≫ leftJoinExtensionsProjection p.hom = i ≫ b
      rw [simplicialJoinUnderRight_homEquiv_projection]
      exact po.w_assoc f
    obtain ⟨l⟩ := ((h i inferInstance).sq_hasLift sq).exists_lift
    let c := (adj.homEquiv D p).symm l.l
    have hd : (simplicialJoinUnderRight P).map i ≫ c = d :=
      (adj.homEquiv_naturality_left_symm (Y := p) i l.l).symm.trans
        ((congrArg (adj.homEquiv A p).symm l.fac_left).trans
          ((adj.homEquiv A p).symm_apply_apply d))
    have hb : simplicialJoinInl D P ≫ c.right = b :=
      (simplicialJoinUnderRight_homEquiv_projection c).symm.trans
        ((congrArg (· ≫ q) ((adj.homEquiv D p).apply_symm_apply l.l)).trans l.fac_right)
    let m : simplicialJoin D P ⟶ X := c.right
    let e := simplicialJoinStdIso.{u} (n + 1) 0
    refine ⟨e.inv ≫ m, po.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, suffixPointJoinBoundaryToBoundary_ι n, Category.assoc,
        Iso.hom_inv_id_assoc]
      exact congrArg Under.Hom.right hd
    · rw [← Category.assoc, suffixPointJoinBaseToBoundary_ι, ← suffixPointJoinStdIso_base,
        Category.assoc, Iso.hom_inv_id_assoc]
      exact hb

/-- HTT Definition 1.2.12.3. For any simplicial set, strong finality is
equivalent to the trivial fibration condition on the overcategory projection. -/
theorem isFinal_iff_rlp_leftJoinExtensionsProjection {X : SSet.{u}} (y : X _⦋0⦌) :
    IsFinal X y ↔ (monomorphisms SSet.{u}).rlp
      (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) :=
  ⟨rlp_leftJoinExtensionsProjection_of_isFinal y, isFinal_of_rlp_leftJoinExtensionsProjection y⟩

end LeanFormalizations.Quasicategories
