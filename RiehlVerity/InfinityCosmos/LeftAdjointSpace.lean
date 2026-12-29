module

public import LeanFormalizations.Quasicategories.SimplicialSum
public import LeanFormalizations.Quasicategories.EquivalenceCoreKan
public import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity
public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryRepresentables
import all LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# The space of left adjoints

Riehl–Verity, [*Homotopy coherent adjunctions and the formal theory of monads*,
Definition 4.4.15, p. 855](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/adjunctions.pdf#page=54).

Work in the coproduct presentation over **all** pairs of objects. Membership
asks only for existence of right adjoints in the homotopy 2-category, with
no global choice of adjunction or coherence on representatives. This does
not identify the ambient coproduct with an icon object.
-/

@[expose] public section

open CategoryTheory Opposite SimplicialCategory SSet
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

variable {X : SSet.{v}} (P : X _⦋0⦌ → Prop)

/-- The full simplicial subset of the core on a given collection of vertices. -/
def fullCore : X.Subcomplex where
  obj d := { z | z ∈ (equivalenceCore X).obj d ∧
    ∀ θ : ⦋0⦌ ⟶ d.unop, P (X.map θ.op z) }
  map f _ h := by
    refine ⟨(equivalenceCore X).map f h.1, fun θ ↦ ?_⟩
    have e := h.2 (θ ≫ f.unop)
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at e

theorem fullCore_vertex (a : X _⦋0⦌) :
    a ∈ (fullCore P).obj (op ⦋0⦌) ↔ P a := by
  constructor
  · intro h
    simpa using h.2 (𝟙 _)
  · intro h
    constructor
    · intro θ
      have e : θ = SimplexCategory.σ 0 := Subsingleton.elim _ _
      subst θ
      exact ⟨(Edge.InvStruct.invStructId a).ofEq rfl⟩
    · intro θ
      rw [Subsingleton.elim θ (𝟙 _)]
      simpa

theorem fullCore_edge [X.Quasicategory] {a b : X _⦋0⦌} (e : Edge a b) :
    e.edge ∈ (fullCore P).obj (op ⦋1⦌) ↔
      IsIso (HomotopyCategory.homMk e) ∧ P a ∧ P b := by
  have src : X.δ 1 e.edge = a := e.src_eq
  have tgt : X.δ 0 e.edge = b := e.tgt_eq
  constructor
  · intro h
    exact ⟨(edge_mem_equivalenceCore_iff_isIso_homMk e).mp h.1,
      src ▸ (show P (X.δ 1 e.edge) from h.2 (SimplexCategory.δ 1)),
      tgt ▸ (show P (X.δ 0 e.edge) from h.2 (SimplexCategory.δ 0))⟩
  · rintro ⟨hi, ha, hb⟩
    refine ⟨(edge_mem_equivalenceCore_iff_isIso_homMk e).mpr hi, fun θ ↦ ?_⟩
    have : θ = SimplexCategory.δ 1 ∨ θ = SimplexCategory.δ 0 := by
      change ⦋0⦌ ⟶ ⦋1⦌ at θ
      generalize h : θ.toOrderHom 0 = t
      fin_cases t
      · exact Or.inl (SimplexCategory.Hom.ext_zero_left _ _ h)
      · exact Or.inr (SimplexCategory.Hom.ext_zero_left _ _ h)
    rcases this with rfl | rfl
    · exact (show P (X.δ 1 e.edge) by rwa [src])
    · exact (show P (X.δ 0 e.edge) by rwa [tgt])

/-- Horns of dimension at least two already prescribe all vertices.
In dimension one take a degenerate edge instead. -/
theorem fullCore_kan [X.Quasicategory] : KanComplex (fullCore P : SSet) := by
  apply (kanComplex_iff_hornFilling _).mpr
  intro n i f
  cases n with
  | zero =>
    obtain ⟨j, hj⟩ := exists_ne i
    let x := f.app _ (horn.face i j hj)
    refine ⟨SSet.const x, ?_⟩
    apply horn.hom_ext
    intro k hk
    have e : k = j := by omega
    subst k
    change x = (fullCore P : SSet).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
    simp
  | succ n =>
    let j := Subcomplex.homOfLE (show fullCore P ≤ equivalenceCore X from fun _ _ h ↦ h.1)
    have := kanComplex_equivalenceCore X
    obtain ⟨g, hg⟩ := KanComplex.hornFilling (f ≫ j)
    have h : Subcomplex.range (g ≫ (equivalenceCore X).ι) ≤ fullCore P := by
      rintro d _ ⟨z, rfl⟩
      refine ⟨(g.app d z).property, fun θ ↦ ?_⟩
      rw [← NatTrans.naturality_apply]
      let w : (Λ[n + 2, i] : SSet.{v}) _⦋0⦌ :=
        ⟨(Δ[n + 2] : SSet.{v}).map θ.op z, by rw [horn_obj_zero]; trivial⟩
      have eq := ConcreteCategory.congr_hom (congr_app (congrArg
        (fun l ↦ l ≫ (equivalenceCore X).ι) hg) (op ⦋0⦌)) w
      exact eq ▸ (fullCore_vertex P (f.app _ w).val).mp (f.app _ w).property
    refine ⟨Subcomplex.lift _ h, ?_⟩
    rw [← cancel_mono (fullCore P).ι, Category.assoc, Subcomplex.lift_ι]
    exact congrArg (fun l ↦ l ≫ (equivalenceCore X).ι) hg

end LeanFormalizations.Quasicategories

namespace LeanFormalizations.InfinityCosmos.LeftAdjointSpace

open HomotopyTwoCategory Quasicategories SimplicialSum

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The existence test in the homotopy 2-category. -/
def qualifies (x y : C) (a : (sHom x y) _⦋0⦌) : Prop :=
  ∃ g : of y ⟶ of x, Nonempty (Bicategory.Adjunction (ofHom ((homEquiv' x y).symm a)) g)

variable (C)

/-- All enriched arrows, in the coproduct presentation of 4.4.15. -/
abbrev arrows := total (fun p : C × C ↦ sHom p.1 p.2)

/-- The simplicial subset of left adjoints. -/
def space : (arrows C).Subcomplex :=
  selected (fun p : C × C ↦ sHom p.1 p.2) (fun p ↦ fullCore (qualifies p.1 p.2))

variable {C} {x y : C}

theorem vertex_iff (f : x ⟶ y) :
    (⟨(x, y), homEquiv' x y f⟩ : (arrows C) _⦋0⦌) ∈ (space C).obj (op ⦋0⦌) ↔
      ∃ g : of y ⟶ of x, Nonempty (Bicategory.Adjunction (ofHom f) g) := by
  refine (fullCore_vertex (qualifies x y) (homEquiv' x y f)).trans ?_
  unfold qualifies
  rw [Equiv.symm_apply_apply]

theorem edge_iff [Quasicategory (sHom x y)] {a b : (sHom x y) _⦋0⦌} (e : Edge a b) :
    (⟨(x, y), e.edge⟩ : (arrows C) _⦋1⦌) ∈ (space C).obj (op ⦋1⦌) ↔
      IsIso (HomotopyCategory.homMk e) ∧ qualifies x y a ∧ qualifies x y b :=
  fullCore_edge (qualifies x y) e

theorem mem_iff [Quasicategory (sHom x y)] {d : SimplexCategoryᵒᵖ} (z : (sHom x y).obj d) :
    (⟨(x, y), z⟩ : (arrows C).obj d) ∈ (space C).obj d ↔
      (∀ θ : ⦋1⦌ ⟶ d.unop,
        IsIso (HomotopyCategory.homMk (Edge.mk' ((sHom x y).map θ.op z)))) ∧
      ∀ θ : ⦋0⦌ ⟶ d.unop, qualifies x y ((sHom x y).map θ.op z) := by
  apply and_congr_left'
  exact forall_congr' fun θ ↦ edge_mem_equivalenceCore_iff.symm.trans
    (edge_mem_equivalenceCore_iff_isIso_homMk (Edge.mk' ((sHom x y).map θ.op z)))

variable (C) [∀ x y : C, Quasicategory (sHom x y)]

/-- The global Kan assertion, with no restriction on the universe of objects. -/
theorem kan : KanComplex (space C : SSet.{max u v}) :=
  kan_selected _ (fun p : C × C ↦ fullCore (qualifies p.1 p.2))
    (fun p ↦ fullCore_kan (qualifies p.1 p.2))

end

end LeanFormalizations.InfinityCosmos.LeftAdjointSpace
