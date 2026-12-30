module

public import LeanFormalizations.CategoryTheory.EilenbergZilberBoundary
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Cellular attachments of Eilenberg–Zilber presheaves

Cisinski, *Higher Categories and Homotopical Algebra*, Theorem 1.3.8.
The relative skeleton attaches the missing nondegenerate sections of the
specified degree along the boundaries of their lifted representables.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace LeanFormalizations.EilenbergZilber

variable {A : Type u} [Category.{v} A] (E : EilenbergZilber A)

/-- The relative skeleton at strict bound `k`, including the given subpresheaf. -/
def relativeSkeletonLT {F : Aᵒᵖ ⥤ Type w} (X : Subfunctor F) (k : ℕ) : Subfunctor F :=
  X ⊔ E.skeletonLT F k

@[simp]
theorem relativeSkeletonLT_zero {F : Aᵒᵖ ⥤ Type w} (X : Subfunctor F) :
    E.relativeSkeletonLT X 0 = X := by simp [relativeSkeletonLT]

theorem relativeSkeletonLT_mono {F : Aᵒᵖ ⥤ Type w} (X : Subfunctor F) :
    Monotone (E.relativeSkeletonLT X) :=
  fun _ _ h => sup_le_sup_left (E.skeletonLT_mono F h) X

/-- Each relative cell is an actual nondegenerate section of degree `n`
that is missing from the given subpresheaf. -/
structure RelativeCell {F : Aᵒᵖ ⥤ Type w} (X : Subfunctor F) (n : ℕ) where
  shape : A
  generator : F.obj (op shape)
  nondegenerate : E.Nondegenerate F generator
  degree_eq : E.degree shape = n
  missing : generator ∉ X.obj (op shape)

variable {F : Aᵒᵖ ⥤ Type (max u v w)} {X : Subfunctor F} {n : ℕ}

/-- The representable of a relative cell, lifted to the presheaf universe. -/
abbrev cellRepresentable (c : E.RelativeCell X n) : Aᵒᵖ ⥤ Type (max u v w) :=
  uliftYoneda.{max u w}.obj c.shape

/-- The actual boundary presheaf of a relative cell. -/
abbrev cellBoundary (c : E.RelativeCell X n) : Aᵒᵖ ⥤ Type (max u v w) :=
  (E.boundary c.shape).uliftFunctor.{max u w}

/-- The coproduct of the actual boundary inclusions. -/
noncomputable def relativeCellBoundaryInclusion (X : Subfunctor F) (n : ℕ) :
    (∐ fun c : E.RelativeCell X n => E.cellBoundary c) ⟶
      (∐ fun c : E.RelativeCell X n => E.cellRepresentable c) :=
  Limits.Sigma.map fun c => (E.boundary c.shape).uliftFunctorInclusion

private theorem mem_of_restrict_of_splitEpi {a b : A} (f : a ⟶ b)
    (hf : IsSplitEpi f) (x : F.obj (op b)) (hx : restrict F f x ∈ X.obj (op a)) :
    x ∈ X.obj (op b) := by
  obtain ⟨⟨s, hs⟩⟩ := hf.exists_splitEpi
  have hr : restrict F s (restrict F f x) ∈ X.obj (op b) := X.map s.op hx
  rwa [← restrict_comp, hs, restrict_id] at hr

/-- The characteristic image of a boundary arrow is already in the previous
relative skeleton. Conversely, no point outside that boundary lands there. -/
theorem cell_restrict_mem_relativeSkeletonLT_iff (c : E.RelativeCell X n)
    {a : A} (f : a ⟶ c.shape) :
    restrict F f c.generator ∈ (E.relativeSkeletonLT X n).obj (op a) ↔ E.boundary c.shape f := by
  constructor
  · intro hx
    by_contra h
    have hf : IsSplitEpi f := by
      by_contra hn
      exact h ((E.mem_boundary_iff_not_splitEpi f).2 hn)
    rcases hx with hx | hx
    · exact c.missing (mem_of_restrict_of_splitEpi f hf c.generator hx)
    · let P : E.Decomposition F (restrict F f c.generator) :=
        ⟨c.shape, f, c.generator, E.negative_of_splitEpi f hf, c.nondegenerate, rfl⟩
      have hd := (E.mem_skeletonLT_iff_degree_generator F n P).1 hx
      simp [P, c.degree_eq] at hd
  · rintro ⟨b, hb, g, h, rfl⟩
    exact Or.inr ⟨b, g, restrict F h c.generator, hb.trans_le c.degree_eq.le,
      (restrict_comp F g h c.generator).symm⟩

private theorem cell_restrict_mem_next (c : E.RelativeCell X n)
    {a : A} (f : a ⟶ c.shape) :
    restrict F f c.generator ∈ (E.relativeSkeletonLT X (n + 1)).obj (op a) :=
  Or.inr ⟨c.shape, f, c.generator, by simp [c.degree_eq], rfl⟩

/-- The maps of the lifted representables into the next relative skeleton
are the characteristic maps of their actual generating sections. -/
noncomputable def relativeCellAttach (X : Subfunctor F) (n : ℕ) :
    (∐ fun c : E.RelativeCell X n => E.cellRepresentable c) ⟶
      (E.relativeSkeletonLT X (n + 1)).toFunctor :=
  Sigma.desc fun c => uliftYonedaEquiv.symm
    ⟨c.generator, by
      have hm := E.cell_restrict_mem_next c (𝟙 c.shape)
      rw [restrict_id] at hm
      exact hm⟩

/-- The top map is obtained by restricting the characteristic maps to the
actual boundaries and taking their coproduct. -/
noncomputable def relativeCellAttachBoundary (X : Subfunctor F) (n : ℕ) :
    (∐ fun c : E.RelativeCell X n => E.cellBoundary c) ⟶
      (E.relativeSkeletonLT X n).toFunctor :=
  Sigma.desc fun c =>
    Subfunctor.lift ((E.boundary c.shape).uliftFunctorInclusion ≫
      uliftYonedaEquiv.symm c.generator) (by
      rintro a _ ⟨f, rfl⟩
      exact (E.cell_restrict_mem_relativeSkeletonLT_iff c f.down.1).2 f.down.2)

/-- The right edge of the relative attachment square. -/
def relativeSkeletonLTInclusion (X : Subfunctor F) (n : ℕ) :
    (E.relativeSkeletonLT X n).toFunctor ⟶ (E.relativeSkeletonLT X (n + 1)).toFunctor :=
  Subfunctor.homOfLe (E.relativeSkeletonLT_mono X (Nat.le_succ n))

private noncomputable def coproductAt {J : Type (max u v w)}
    (G : J → Aᵒᵖ ⥤ Type (max u v w)) (a : Aᵒᵖ) :
    (∐ G).obj a ≅ (Σ j, (G j).obj a) :=
  sigmaObjIso G a ≪≫ Types.coproductIso (fun j => (G j).obj a)

private theorem coproductAt_ι {J : Type (max u v w)}
    (G : J → Aᵒᵖ ⥤ Type (max u v w)) (a : Aᵒᵖ) (j : J) (x : (G j).obj a) :
    (coproductAt G a).hom ((Sigma.ι G j).app a x) = ⟨j, x⟩ := by
  change ((Sigma.ι G j).app a ≫ (sigmaObjIso G a).hom ≫
    (Types.coproductIso (fun j => (G j).obj a)).hom) x = _
  rw [← Category.assoc, ι_comp_sigmaObjIso_hom G a j]
  exact Types.coproductIso_ι_comp_hom_apply _ _ _

private theorem exists_coproduct_ι {J : Type (max u v w)}
    (G : J → Aᵒᵖ ⥤ Type (max u v w)) (a : Aᵒᵖ) (z : (∐ G).obj a) :
    ∃ (j : J) (x : (G j).obj a), (Sigma.ι G j).app a x = z := by
  let p := (coproductAt G a).hom z
  refine ⟨p.1, p.2, (coproductAt G a).toEquiv.injective ?_⟩
  exact coproductAt_ι G a p.1 p.2

/-- The bottom map evaluates a representable arrow as restriction of the
corresponding nondegenerate generator. -/
theorem relativeCellAttach_ι_app_val (c : E.RelativeCell X n) (a : A)
    (f : (E.cellRepresentable c).obj (op a)) :
    ((E.relativeCellAttach X n).app (op a)
      ((Sigma.ι (fun c : E.RelativeCell X n => E.cellRepresentable c) c).app (op a) f)).1 =
      restrict F f.down c.generator := by
  change (((Sigma.ι _ c ≫ E.relativeCellAttach X n).app (op a)) f).1 = _
  rw [relativeCellAttach, Sigma.ι_comp_desc]
  rfl

/-- The top map restricts the same generator along a boundary arrow. -/
theorem relativeCellAttachBoundary_ι_app_val (c : E.RelativeCell X n) (a : A)
    (f : (E.cellBoundary c).obj (op a)) :
    ((E.relativeCellAttachBoundary X n).app (op a)
      ((Sigma.ι (fun c : E.RelativeCell X n => E.cellBoundary c) c).app (op a) f)).1 =
      restrict F f.down.1 c.generator := by
  change (((Sigma.ι _ c ≫ E.relativeCellAttachBoundary X n).app (op a)) f).1 = _
  rw [relativeCellAttachBoundary, Sigma.ι_comp_desc]
  rfl

private theorem relativeCellBoundaryInclusion_ι_app (c : E.RelativeCell X n) (a : A)
    (f : (E.cellBoundary c).obj (op a)) :
    (E.relativeCellBoundaryInclusion X n).app (op a)
        ((Sigma.ι (fun c : E.RelativeCell X n => E.cellBoundary c) c).app (op a) f) =
      (Sigma.ι (fun c : E.RelativeCell X n => E.cellRepresentable c) c).app (op a)
        (ULift.up f.down.1) := by
  change ((Sigma.ι _ c ≫ E.relativeCellBoundaryInclusion X n).app (op a)) f = _
  rw [relativeCellBoundaryInclusion, Sigma.ι_map]
  rfl

private theorem relativeCellBoundaryInclusion_app_injective (X : Subfunctor F) (n : ℕ) (a : A) :
    Function.Injective ((E.relativeCellBoundaryInclusion X n).app (op a)) := by
  intro x y h
  obtain ⟨c, f, rfl⟩ := exists_coproduct_ι (fun c : E.RelativeCell X n => E.cellBoundary c) (op a) x
  obtain ⟨d, g, rfl⟩ := exists_coproduct_ι (fun c : E.RelativeCell X n => E.cellBoundary c) (op a) y
  rw [E.relativeCellBoundaryInclusion_ι_app c a f,
    E.relativeCellBoundaryInclusion_ι_app d a g] at h
  let G (c : E.RelativeCell X n) := E.cellRepresentable c
  let f' : (G c).obj (op a) := ULift.up f.down.1
  let g' : (G d).obj (op a) := ULift.up g.down.1
  have h' : (⟨c, f'⟩ : Σ j, (G j).obj (op a)) = ⟨d, g'⟩ :=
    (coproductAt_ι G (op a) c f').symm.trans
      ((congrArg ((coproductAt G (op a)).hom) h).trans (coproductAt_ι G (op a) d g'))
  obtain ⟨rfl, hf⟩ := Sigma.mk.inj h'
  have hfg : f.down.1 = g.down.1 := congrArg ULift.down (eq_of_heq hf)
  have heq : f = g := congrArg ULift.up (Subtype.ext hfg)
  rw [heq]

/-- The characteristic maps and the actual inclusions form a commuting square. -/
theorem relativeCellAttach_comm (X : Subfunctor F) (n : ℕ) :
    E.relativeCellAttachBoundary X n ≫ E.relativeSkeletonLTInclusion X n =
      E.relativeCellBoundaryInclusion X n ≫ E.relativeCellAttach X n := by
  apply NatTrans.ext
  funext a
  obtain ⟨a⟩ := a
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨c, f, rfl⟩ := exists_coproduct_ι (fun c : E.RelativeCell X n => E.cellBoundary c) (op a) z
  apply Subtype.ext
  let g := (Sigma.ι (fun c : E.RelativeCell X n => E.cellBoundary c) c).app (op a) f
  change ((E.relativeCellAttachBoundary X n).app (op a) g).1 =
    ((E.relativeCellAttach X n).app (op a)
      ((E.relativeCellBoundaryInclusion X n).app (op a) g)).1
  rw [E.relativeCellBoundaryInclusion_ι_app c a f,
    E.relativeCellAttachBoundary_ι_app_val c a f]
  exact (E.relativeCellAttach_ι_app_val c a (ULift.up f.down.1)).symm

/-- The actual boundary coproduct is pulled back from the previous stage. -/
theorem isPullback_relativeCellAttach (X : Subfunctor F) (n : ℕ) :
    IsPullback (E.relativeCellAttachBoundary X n) (E.relativeCellBoundaryInclusion X n)
      (E.relativeSkeletonLTInclusion X n) (E.relativeCellAttach X n) := by
  apply IsPullback.of_forall_isPullback_app
  intro a
  apply (Types.isPullback_iff _ _ _ _).2
  refine ⟨NatTrans.congr_app (E.relativeCellAttach_comm X n) a, ?_, ?_⟩
  · intro x y h
    exact E.relativeCellBoundaryInclusion_app_injective X n a.unop h.2
  · intro x z heq
    obtain ⟨c, f, rfl⟩ := exists_coproduct_ι (fun c : E.RelativeCell X n => E.cellRepresentable c) a z
    have hval : x.1 = restrict F f.down c.generator := by
      calc
        _ = _ := congrArg Subtype.val heq
        _ = _ := E.relativeCellAttach_ι_app_val c a.unop f
    have hf : E.boundary c.shape f.down := (E.cell_restrict_mem_relativeSkeletonLT_iff c f.down).1
      (hval ▸ x.2)
    let g : (E.cellBoundary c).obj a := ULift.up ⟨f.down, hf⟩
    refine ⟨(Sigma.ι (fun c : E.RelativeCell X n => E.cellBoundary c) c).app a g, ?_, ?_⟩
    · exact Subtype.ext ((E.relativeCellAttachBoundary_ι_app_val c a.unop g).trans hval.symm)
    · exact E.relativeCellBoundaryInclusion_ι_app c a.unop g

private theorem relativeCellAttach_jointly_surjective (X : Subfunctor F) (n : ℕ) (a : Aᵒᵖ) :
    Set.range ((E.relativeSkeletonLTInclusion X n).app a) ⊔
      Set.range ((E.relativeCellAttach X n).app a) = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x.1 ∈ (E.relativeSkeletonLT X n).obj a
  · exact Or.inl ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
  · obtain ⟨P, _, _⟩ := E.existsUnique_decomposition F x.1
    have hul : x.1 ∈ (E.skeletonLT F (n + 1)).obj a :=
      x.2.resolve_left fun h => hx (Or.inl h)
    have hd : E.degree P.shape = n := le_antisymm
      (Nat.lt_succ_iff.mp ((E.mem_skeletonLT_iff_degree_generator F (n + 1) P).1 hul))
      (le_of_not_gt fun h => hx (Or.inr ((E.mem_skeletonLT_iff_degree_generator F n P).2 h)))
    have hm : P.generator ∉ X.obj (op P.shape) := by
      intro h
      have hr : restrict F P.degeneracy P.generator ∈ X.obj a := X.map P.degeneracy.op h
      rw [P.restrict_eq] at hr
      exact hx (Or.inl hr)
    let c : E.RelativeCell X n := ⟨P.shape, P.generator, P.nondegenerate, hd, hm⟩
    exact Or.inr ⟨(Sigma.ι (fun c : E.RelativeCell X n => E.cellRepresentable c) c).app a
        (ULift.up P.degeneracy),
      Subtype.ext ((E.relativeCellAttach_ι_app_val c a.unop (ULift.up P.degeneracy)).trans
        P.restrict_eq)⟩

private theorem negative_of_not_mem_range (c : E.RelativeCell X n) {a : A}
    (f : (E.cellRepresentable c).obj (op a))
    (hf : (Sigma.ι (fun c : E.RelativeCell X n => E.cellRepresentable c) c).app (op a) f ∉
      Set.range ((E.relativeCellBoundaryInclusion X n).app (op a))) : E.negative f.down := by
  apply E.negative_of_splitEpi
  by_contra hsplit
  have h := (E.mem_boundary_iff_not_splitEpi f.down).2 hsplit
  let g : (E.cellBoundary c).obj (op a) := ULift.up ⟨f.down, h⟩
  exact hf ⟨(Sigma.ι (fun c : E.RelativeCell X n => E.cellBoundary c) c).app (op a) g,
    E.relativeCellBoundaryInclusion_ι_app c a g⟩

private theorem relativeCellAttach_injective_on_complement (X : Subfunctor F) (n : ℕ)
    (a : Aᵒᵖ) (x y : (∐ fun c : E.RelativeCell X n => E.cellRepresentable c).obj a)
    (hx : x ∉ Set.range ((E.relativeCellBoundaryInclusion X n).app a))
    (hy : y ∉ Set.range ((E.relativeCellBoundaryInclusion X n).app a))
    (hxy : (E.relativeCellAttach X n).app a x = (E.relativeCellAttach X n).app a y) : x = y := by
  classical
  obtain ⟨c, f, rfl⟩ := exists_coproduct_ι (fun c : E.RelativeCell X n => E.cellRepresentable c) a x
  obtain ⟨d, g, rfl⟩ := exists_coproduct_ι (fun c : E.RelativeCell X n => E.cellRepresentable c) a y
  have h : restrict F f.down c.generator = restrict F g.down d.generator := by
    calc
      _ = _ := (E.relativeCellAttach_ι_app_val c a.unop f).symm
      _ = _ := congrArg Subtype.val hxy
      _ = _ := E.relativeCellAttach_ι_app_val d a.unop g
  let P : E.Decomposition F (restrict F f.down c.generator) :=
    ⟨c.shape, f.down, c.generator, E.negative_of_not_mem_range c f hx, c.nondegenerate, rfl⟩
  let Q : E.Decomposition F (restrict F f.down c.generator) :=
    ⟨d.shape, g.down, d.generator, E.negative_of_not_mem_range d g hy, d.nondegenerate, h.symm⟩
  obtain ⟨_, _, unique⟩ := E.existsUnique_decomposition F (restrict F f.down c.generator)
  have hpq : P = Q := (unique P trivial).trans (unique Q trivial).symm
  have hdata := congrArg (fun R : E.Decomposition F (restrict F f.down c.generator) =>
    (⟨R.shape, R.generator, R.degeneracy⟩ : Σ b : A, F.obj (op b) × (a.unop ⟶ b))) hpq
  rcases c with ⟨c, xc, hnc, hdc, hmc⟩
  rcases d with ⟨d, xd, hnd, hdd, hmd⟩
  rcases f with ⟨f⟩
  rcases g with ⟨g⟩
  change (⟨c, xc, f⟩ : Σ b : A, F.obj (op b) × (a.unop ⟶ b)) = ⟨d, xd, g⟩ at hdata
  obtain ⟨rfl, heq⟩ := Sigma.mk.inj hdata
  have heq' : (xc, f) = (xd, g) := eq_of_heq heq
  obtain rfl := congrArg Prod.fst heq'
  obtain rfl := congrArg Prod.snd heq'
  rfl

/-- Cisinski 1.3.8. The next relative skeleton is obtained from the previous
stage by attaching the missing nondegenerate representable cells of degree
`n` along the coproduct of their actual boundaries. -/
theorem isPushout_relativeCellAttach (X : Subfunctor F) (n : ℕ) :
    IsPushout (E.relativeCellAttachBoundary X n) (E.relativeCellBoundaryInclusion X n)
      (E.relativeSkeletonLTInclusion X n) (E.relativeCellAttach X n) := by
  apply IsPushout.of_forall_isPushout_app
  intro a
  have hr : Mono (E.relativeSkeletonLTInclusion X n) := by
    unfold relativeSkeletonLTInclusion
    infer_instance
  let : Mono ((E.relativeSkeletonLTInclusion X n).app a) :=
    (NatTrans.mono_iff_mono_app (E.relativeSkeletonLTInclusion X n)).1 hr a
  exact Types.isPushout_of_isPullback_of_mono' ((E.isPullback_relativeCellAttach X n).app a)
    (E.relativeCellAttach_jointly_surjective X n a)
    (E.relativeCellAttach_injective_on_complement X n a)

end LeanFormalizations.EilenbergZilber
