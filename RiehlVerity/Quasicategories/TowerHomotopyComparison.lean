module

public import LeanFormalizations.InfinityCosmos.QuasicategoryTowers
public import LeanFormalizations.Quasicategories.HomotopyPullbackComparison
public import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
public import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
public import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Homotopy categories of inverse sequences

[Riehl–Verity, *Elements of ∞-Category Theory*, Lemma 3.1.6 and
Exercise 3.1.iv, pp.67–68](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=81).

Choose representatives of compatible homotopy classes one stage at a
time, fixing the edge chosen at the preceding stage. To detect invertibility
we use the same procedure on extensions to the walking isomorphism,
lifting along the induced Kan fibrations of equivalence cores.

Mathlib [natural transformations on inverse sequences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/OfSequence.lean#L171-L185)
by Joël Riou (copyright 2024), [limits of types](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Types/Limits.lean#L37-L61)
by Kim Morrison and Reid Barton (copyright 2018 Kim Morrison),
[limits of categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Cat/Limit.lean#L160-L170)
by Kim Morrison (copyright 2020), [the nerve](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L164-L205)
by Joël Riou (copyright 2022). Apache-2.0, see
`LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.TowerHomotopyComparison

noncomputable section

private abbrev step (n : ℕ) : op (n + 1) ⟶ op n := (homOfLE (Nat.le_succ n)).op

private theorem ext_types {G : ℕᵒᵖ ⥤ Type u} {c : Cone G} (hc : IsLimit c)
    {x y : c.pt} (h : ∀ n, c.π.app (op n) x = c.π.app (op n) y) : x = y :=
  ((Types.isLimit_iff_bijective_sectionOfCone c).mp ⟨hc⟩).injective
    (Subtype.ext (funext fun j ↦ h j.unop))

private theorem ext_cat {G : ℕᵒᵖ ⥤ Cat.{u,u}} {d : Cone G} (hd : IsLimit d)
    {x y : d.pt} {a b : x ⟶ y}
    (h : ∀ n, (d.π.app (op n)).toFunctor.map a = (d.π.app (op n)).toFunctor.map b) :
    a = b := by
  have he : nerve.edgeMk a = nerve.edgeMk b := by
    apply Edge.ext
    apply ext_types (isLimitOfPreserves ((evaluation _ _).obj (op ⦋1⦌))
      (isLimitOfPreserves nerveFunctor hd))
    intro n
    exact (nerveMap_app_mk₁ (d.π.app (op n)).toFunctor a).trans
      ((congrArg ComposableArrows.mk₁ (h n)).trans
        (nerveMap_app_mk₁ (d.π.app (op n)).toFunctor b).symm)
  exact (nerve.homEquiv_edgeMk a).symm.trans
    ((congrArg nerve.homEquiv he).trans (nerve.homEquiv_edgeMk b))

variable {F : ℕᵒᵖ ⥤ SSet.{u}} {c : Cone F} (hc : IsLimit c)

local notation "D" => F ⋙ hoFunctor
/-- The categorical limit, with its strict projections. -/
abbrev target (F : ℕᵒᵖ ⥤ SSet.{u}) : Cat.{u,u} := limit (F ⋙ hoFunctor)
local notation "L" => target F
local notation "π" => limit.π (F ⋙ hoFunctor)

/-- The functor into the strict limit of the homotopy categories. -/
@[expose] def comparison (c : Cone F) : c.pt.HomotopyCategory ⥤ L :=
  (limit.lift D (hoFunctor.mapCone c)).toFunctor

theorem comparison_π (c : Cone F) (j : ℕᵒᵖ) :
    comparison c ⋙ (π j).toFunctor = mapHomotopyCategory (c.π.app j) :=
  congrArg Cat.Hom.toFunctor (limit.lift_π (hoFunctor.mapCone c) j)

private theorem obj_fac (c : Cone F) (x : c.pt.HomotopyCategory) (j : ℕᵒᵖ) :
    (π j).toFunctor.obj ((comparison c).obj x) =
      (mapHomotopyCategory (c.π.app j)).obj x := Functor.congr_obj (comparison_π c j) x

include hc in
/-- Objects of the strict limit are precisely compatible families of vertices. -/
theorem comparison_bijective : Function.Bijective (comparison c).obj := by
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)
  let hc₀ := isLimitOfPreserves ev hc
  constructor
  · intro x y h
    apply HomotopyCategory.objEquiv.injective
    apply ext_types hc₀
    intro n
    exact congrArg HomotopyCategory.objEquiv ((obj_fac c x (op n)).symm.trans
      ((congrArg (π (op n)).toFunctor.obj h).trans (obj_fac c y (op n))))
  · intro z
    let xs (j : ℕᵒᵖ) := HomotopyCategory.objEquiv ((π j).toFunctor.obj z)
    have w : xs ∈ (F ⋙ ev).sections := by
      intro i j k
      exact congrArg HomotopyCategory.objEquiv
        (Functor.congr_obj (congrArg Cat.Hom.toFunctor (limit.w D k)) z)
    obtain ⟨x, hx, _⟩ := (Types.isLimit_iff _).mp ⟨hc₀⟩ xs w
    refine ⟨HomotopyCategory.mk x, ?_⟩
    apply (nerveEquiv (C := L)).symm.injective
    apply ext_types (isLimitOfPreserves ev (isLimitOfPreserves nerveFunctor (limit.isLimit D)))
    intro n
    apply nerveEquiv.injective
    exact (obj_fac c (HomotopyCategory.mk x) (op n)).trans
      (congrArg (HomotopyCategory.mk (X := F.obj (op n))) (hx (op n)))

private theorem sequence {T : ℕ → Type*} (r : ∀ n, T n → T (n + 1) → Prop)
    (z : T 0) (s : ∀ n x, ∃ y, r n x y) : ∃ t : ∀ n, T n, ∀ n, r n (t n) (t (n + 1)) :=
  ⟨Nat.rec (motive := T) z (fun n x ↦ (s n x).choose), fun n ↦ (s n _).choose_spec⟩

private theorem assemble {X : SSet.{u}} (hc : IsLimit c)
    (g : ∀ n, X ⟶ F.obj (op n)) (h : ∀ n, g (n + 1) ≫ F.map (step n) = g n) :
    ∃ f : X ⟶ c.pt, ∀ n, f ≫ c.π.app (op n) = g n := by
  let a : Cone F := ⟨X, NatTrans.ofOpSequence (F := (Functor.const _).obj X)
    (G := F) g (fun n ↦ (Category.id_comp _).trans (h n).symm)⟩
  exact ⟨hc.lift a, fun n ↦ hc.fac a (op n)⟩

private theorem assemble_edges (hc : IsLimit c) {x y : c.pt _⦋0⦌}
    (g : ∀ n, Edge ((c.π.app (op n)).app _ x) ((c.π.app (op n)).app _ y))
    (h : ∀ n, ((g (n + 1)).map (F.map (step n))).edge = (g n).edge) :
    ∃ e : Edge x y, ∀ n, e.map (c.π.app (op n)) = g n := by
  obtain ⟨f, hf⟩ := assemble (X := Δ[1]) hc (fun n ↦ yonedaEquiv.symm (g n).edge) (by
    intro n
    rw [yonedaEquiv_symm_comp]
    exact congrArg yonedaEquiv.symm (h n))
  let a := yonedaEquiv f
  have ha (n : ℕ) : (c.π.app (op n)).app _ a = (g n).edge := by
    dsimp only [a]
    rw [← yonedaEquiv_comp, hf, Equiv.apply_symm_apply]
  let hc₀ := isLimitOfPreserves ((evaluation _ _).obj (op ⦋0⦌)) hc
  have s : c.pt.δ 1 a = x := by
    apply ext_types hc₀
    intro n
    exact (δ_naturality_apply (c.π.app (op n)) 1 a).trans
      ((congrArg ((F.obj (op n)).δ 1) (ha n)).trans (g n).src_eq)
  have t : c.pt.δ 0 a = y := by
    apply ext_types hc₀
    intro n
    exact (δ_naturality_apply (c.π.app (op n)) 0 a).trans
      ((congrArg ((F.obj (op n)).δ 0) (ha n)).trans (g n).tgt_eq)
  exact ⟨Edge.mk a s t, fun n ↦ Edge.ext (ha n)⟩

private theorem endpoint (c : Cone F) (n : ℕ) (x : c.pt _⦋0⦌) :
    (F.map (step n)).app _ ((c.π.app (op (n + 1))).app _ x) =
      (c.π.app (op n)).app _ x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (c.w (step n)) (op ⦋0⦌)) x

variable (hq : ∀ n : ℕ, (F.obj (op n)).Quasicategory)
  (hp : ∀ n : ℕ, quasicategoryIsofibrations (F.map (homOfLE (Nat.le_succ n)).op))

private def LiftFamily (G : ∀ n : ℕ, c.pt.HomotopyCategory ⥤ (F.obj (op n)).HomotopyCategory) :
    Prop :=
  ∀ {x y : c.pt.HomotopyCategory} (a : ∀ n, (G n).obj x ⟶ (G n).obj y)
    (hx : ∀ n, (mapHomotopyCategory (F.map (step n))).obj ((G (n + 1)).obj x) = (G n).obj x)
    (hy : ∀ n, (mapHomotopyCategory (F.map (step n))).obj ((G (n + 1)).obj y) = (G n).obj y),
    (∀ n, (mapHomotopyCategory (F.map (step n))).map (a (n + 1)) ≫ eqToHom (hy n) =
      eqToHom (hx n) ≫ a n) →
    ∃ b : x ⟶ y, ∀ n, (G n).map b = a n

include hc hq hp in
private theorem lift_family :
    LiftFamily (F := F) (c := c) (fun n ↦ mapHomotopyCategory (c.π.app (op n))) := by
  intro x y a hx hy h
  let x₀ := HomotopyCategory.objEquiv x
  let y₀ := HomotopyCategory.objEquiv y
  let T (n : ℕ) := {e : Edge ((c.π.app (op n)).app _ x₀) ((c.π.app (op n)).app _ y₀) //
    HomotopyCategory.homMk e = a n}
  have rep (n : ℕ) : Nonempty (T n) := by
    let := hq n
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (X := F.obj (op n)) (a n)
    exact ⟨e, he⟩
  let r (n : ℕ) (e : T n) (d : T (n + 1)) := (d.val.map (F.map (step n))).edge = e.val.edge
  have next (n : ℕ) (e : T n) : ∃ d, r n e d := by
    let := hq n
    let p := F.map (step n)
    let : InnerFibration p := ((quasicategoryIsofibrations_iff _).mp (hp n)).1
    let d := (rep (n + 1)).some
    let k := e.val.ofEq (endpoint c n x₀).symm (endpoint c n y₀).symm
    have w : HomotopyCategory.homMk (d.val.map p) = HomotopyCategory.homMk k := by
      change (mapHomotopyCategory p).map (HomotopyCategory.homMk d.val) = _
      rw [d.property]
      apply (cancel_epi (eqToHom (hx n).symm)).1
      have u := homMk_ofEq e.val (endpoint c n x₀).symm (endpoint c n y₀).symm
      rw [e.property] at u
      refine Eq.trans ?_ u.symm
      have h' := h n
      apply (cancel_mono (eqToHom (hy n))).1
      erw [Category.assoc, Category.assoc, h']
      simp
      erw [eqToHom_trans, eqToHom_refl, Category.comp_id]
    obtain ⟨b, hb, hb'⟩ := exists_edge_representative_of_innerFibration p d.val k w
    exact ⟨⟨b, hb'.trans d.property⟩, congrArg Edge.edge hb⟩
  obtain ⟨t, ht⟩ := sequence (T := T) r (rep 0).some next
  obtain ⟨e, he⟩ := assemble_edges hc (x := x₀) (y := y₀) (fun n ↦ (t n).val) ht
  exact ⟨HomotopyCategory.homMk e, fun n ↦
    (congrArg HomotopyCategory.homMk (he n)).trans (t n).property⟩

include hc hq hp in
/-- Lift a compatible family of morphisms with both endpoints prescribed. -/
theorem comparison_full : (comparison c).Full := by
  have lift : LiftFamily (F := F) (c := c) (fun n ↦ comparison c ⋙ (π (op n)).toFunctor) := by
    rw [show (fun n : ℕ ↦ comparison c ⋙ (π (op n)).toFunctor) =
        (fun n ↦ mapHomotopyCategory (c.π.app (op n))) from funext fun n ↦ comparison_π c _]
    exact lift_family hc hq hp
  constructor
  intro x y k
  have w (n : ℕ) : (π (op (n + 1))).toFunctor ⋙ mapHomotopyCategory (F.map (step n)) =
      (π (op n)).toFunctor := congrArg Cat.Hom.toFunctor (limit.w D (step n))
  obtain ⟨t, ht⟩ := lift (x := x) (y := y) (fun n ↦ (π (op n)).toFunctor.map k)
    (fun n ↦ Functor.congr_obj (w n) _) (fun n ↦ Functor.congr_obj (w n) _) (by
      intro n
      have hw := Functor.congr_hom (w n) k
      rw [Functor.comp_map] at hw
      rw [hw]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  exact ⟨t, ext_cat (limit.isLimit D) ht⟩

private abbrev j : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} :=
  yonedaEquiv.symm coherentIso.hom.edge

private theorem extend_over {X Y : SSet.{u}} [Y.Quasicategory] (p : X ⟶ Y)
    (h : quasicategoryIsofibrations p) (a : (Δ[1] : SSet.{u}) ⟶ X)
    (ha : yonedaEquiv a ∈ (equivalenceCore X).obj _)
    (b : coherentIso.{u} ⟶ Y) (hb : j ≫ b = a ≫ p) :
    ∃ d : coherentIso.{u} ⟶ X, j ≫ d = a ∧ d ≫ p = b := by
  let : coherentIso.{u}.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ i hi ↦ coherentIso.rlp_terminal_from i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi))
  have hRange : Subcomplex.range a ≤ equivalenceCore X := by
    rwa [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  let : Fibration (equivalenceCoreMap p) :=
    fibration_equivalenceCoreMap_of_quasicategoryIsofibrations p h
  let : HasLiftingProperty j (equivalenceCoreMap p) :=
    anodyneExtensions_coherentIso_forwardEdge _ (by
      rw [← HomotopicalAlgebra.fibration_iff]
      infer_instance)
  let sq : CommSq (Subcomplex.lift a hRange) j (equivalenceCoreMap p)
      (Subcomplex.lift b (range_le_equivalenceCore_of_kanComplex b)) := ⟨by
    rw [← cancel_mono (equivalenceCore Y).ι]
    simp only [Category.assoc, equivalenceCoreMap_ι, Subcomplex.lift_ι_assoc,
      Subcomplex.lift_ι, hb]⟩
  refine ⟨sq.lift ≫ (equivalenceCore X).ι, ?_, ?_⟩
  · rw [← Category.assoc, sq.fac_left, Subcomplex.lift_ι]
  · rw [Category.assoc, ← equivalenceCoreMap_ι, ← Category.assoc, sq.fac_right,
      Subcomplex.lift_ι]

include hc hq hp in
private theorem extend (a : (Δ[1] : SSet.{u}) ⟶ c.pt)
    (ha : ∀ n : ℕ, yonedaEquiv (a ≫ c.π.app (op n)) ∈ (equivalenceCore (F.obj (op n))).obj _) :
    ∃ d : coherentIso.{u} ⟶ c.pt, j ≫ d = a := by
  let := hq 0
  let T (n : ℕ) := {g : coherentIso.{u} ⟶ F.obj (op n) // j ≫ g = a ≫ c.π.app (op n)}
  obtain ⟨g, hg⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension _).mp
    (edge_mem_equivalenceCore_iff.mp (ha 0))
  let r (n : ℕ) (b : T n) (d : T (n + 1)) := d.val ≫ F.map (step n) = b.val
  have next (n : ℕ) (b : T n) : ∃ d, r n b d := by
    let := hq n
    obtain ⟨d, hd, hd'⟩ := extend_over _ (hp n) _ (ha (n + 1)) b.val (by
      rw [b.property, Category.assoc, c.w])
    exact ⟨⟨d, hd⟩, hd'⟩
  obtain ⟨t, ht⟩ := sequence (T := T) r ⟨g, hg⟩ next
  obtain ⟨d, hd⟩ := assemble hc (fun n ↦ (t n).val) ht
  refine ⟨d, hc.hom_ext fun i ↦ ?_⟩
  rw [Category.assoc, hd i.unop, (t i.unop).property]

include hc hq hp in
/-- Invertibility of a class in the limit is detected at all finite stages. -/
theorem isIso_iff {x y : c.pt.HomotopyCategory} (t : x ⟶ y) :
    IsIso t ↔ ∀ n : ℕ, IsIso ((mapHomotopyCategory (c.π.app (op n))).map t) := by
  constructor
  · intro _ n
    exact (mapHomotopyCategory _).map_isIso t
  · intro h
    let := hq 0
    let := quasicategory_of_isoFibrationTower hc hp
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom (X := c.pt) t
    apply (edge_mem_equivalenceCore_iff_isIso_homMk e).mp
    have ex := extend hc hq hp (yonedaEquiv.symm e.edge) (by
      intro n
      let := hq n
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (edge_mem_equivalenceCore_iff_isIso_homMk (e.map (c.π.app (op n)))).mpr (h n))
    have hm := edge_mem_equivalenceCore_iff.mpr
      ((nonempty_invStruct_iff_exists_coherentIso_extension _).mpr ex)
    rwa [Equiv.apply_symm_apply] at hm

include hc hq hp in
theorem comparison_reflectsIsomorphisms : (comparison c).ReflectsIsomorphisms := by
  constructor
  intro x y t ht
  apply (isIso_iff hc hq hp t).mpr
  intro n
  rw [← comparison_π]
  exact (π (op n)).toFunctor.map_isIso _

include hc hq hp in
/-- Riehl–Verity 3.1.6 and 3.1.iv for any limiting cone of simplicial sets. -/
theorem comparison_isSmothering : IsSmothering (comparison c) :=
  ⟨(comparison_bijective hc).surjective, comparison_full hc hq hp,
    comparison_reflectsIsomorphisms hc hq hp⟩

include hq hp in
/-- Specialization to the chosen limit and Mathlib's canonical comparison. -/
theorem limit_post_isSmothering : IsSmothering (limit.post F hoFunctor).toFunctor :=
  comparison_isSmothering (limit.isLimit F) hq hp

end

end LeanFormalizations.Quasicategories.TowerHomotopyComparison
