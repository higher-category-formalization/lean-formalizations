module

public import LeanFormalizations.Quasicategories.CartesianEdges
public import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# Prescribed Cartesian factoring triangles

Fix the final edge `g`, the long edge `f` and the actual triangle `c` in the base.
These specify a point in the target of the relative overcategory comparison at `g`.
The pullback over that point retains the space of choices, not just existence of a
filler. We compute its vertices on the supplied edges and base simplex.

See [HTT 2.4.1.1 and 2.4.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=133)
(April 2017, printed pp. 115–116). We use the Shared Cartesian-edge predicate;
the pullback and its vertex calculation do not require an inner fibration.
-/

@[expose] public section
open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial CategoryTheory.Prod
universe u
noncomputable section
namespace LeanFormalizations.Quasicategories.CartesianTriangle
set_option backward.isDefEq.respectTransparency false

variable {X S : SSet.{u}}

/-- Read a point of the slice over an `n`-simplex as its `(1+n)`-simplex cone. -/
def read {n : ℕ} {e : (Δ[n] : SSet.{u}) ⟶ X} (v : Δ[0] ⟶ leftJoinExtensions e) :
    (Δ[0 + n + 1] : SSet.{u}) ⟶ X :=
  (simplicialJoinStdIso 0 n).inv ≫ (SSet.yonedaEquiv v).right

/-- Encode a cone with prescribed last block as a point in the slice. -/
def pack {n : ℕ} {e : (Δ[n] : SSet.{u}) ⟶ X} (a : (Δ[0 + n + 1] : SSet.{u}) ⟶ X)
    (w : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n] ≫ (simplicialJoinStdIso 0 n).hom ≫ a = e) :
    Δ[0] ⟶ leftJoinExtensions e :=
  SSet.yonedaEquiv.symm ((leftJoinExtensionsSimplexEquiv e ⦋0⦌).symm ⟨_, w⟩)

theorem read_pack {n : ℕ} {e : (Δ[n] : SSet.{u}) ⟶ X} (a : (Δ[0 + n + 1] : SSet.{u}) ⟶ X) (w) :
    read (pack (e := e) a w) = a := by
  rw [read, pack, Equiv.apply_symm_apply]; exact (simplicialJoinStdIso 0 n).inv_hom_id_assoc a

theorem read_injective {n : ℕ} (e : (Δ[n] : SSet.{u}) ⟶ X) : Function.Injective (read (e := e)) := by
  intro a b h
  apply SSet.yonedaEquiv.injective
  apply Under.UnderMorphism.ext
  exact (cancel_epi (simplicialJoinStdIso 0 n).inv).1 h

private theorem inr_face (n : ℕ) : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n] ≫ (simplicialJoinStdIso 0 n).hom =
    SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌) := simplicialJoinStdIso_inr ..

private theorem inr₀ : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
    stdSimplex.δ (0 : Fin 2) := by
  rw [inr_face]; congr 1; ext i; fin_cases i; rfl
private theorem inr₁ : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 1).hom =
    stdSimplex.δ (0 : Fin 3) := by
  rw [inr_face]; congr 1; ext i; fin_cases i <;> rfl

private theorem restrictFace : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
    (simplicialJoinStdIso 0 1).hom = (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
  have h : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) =
      SimplexCategory.δ (1 : Fin 3) := by decide
  simpa only [CategoryTheory.Functor.map_id, CosimplicialObject.δ, h] using
    simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))

theorem read_last {g : Δ[1] ⟶ X} (v : Δ[0] ⟶ leftJoinExtensions g) :
    stdSimplex.δ (0 : Fin 3) ≫ read v = g := by
  rw [← inr₁, read, Category.assoc, Iso.hom_inv_id_assoc]
  exact Under.w (SSet.yonedaEquiv v)

private theorem read_post {n : ℕ} {e : (Δ[n] : SSet.{u}) ⟶ X} (v : Δ[0] ⟶ leftJoinExtensions e) (p : X ⟶ S) :
    read (v ≫ leftJoinExtensionsPostcomp e p) = read v ≫ p := by
  simp only [read, SSet.yonedaEquiv_comp, Category.assoc]; rfl

private theorem read_restrict {g : Δ[1] ⟶ X} (v : Δ[0] ⟶ leftJoinExtensions g) :
    read (v ≫ leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) g) = stdSimplex.δ (1 : Fin 3) ≫ read v := by
  simp only [read, SSet.yonedaEquiv_comp]
  change (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map _ ≫ _ = _
  have h := congrArg (fun a ↦ (simplicialJoinStdIso.{u} 0 0).inv ≫ a ≫ (simplicialJoinStdIso 0 1).inv) restrictFace
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h
  rw [← Category.assoc, h, Category.assoc]

/-- Boundary data in the last 2-horn, together with the actual chosen 2-simplex below it. -/
structure Boundary (p : X ⟶ S) (g : Δ[1] ⟶ X) where
  long : Δ[1] ⟶ X
  base : Δ[2] ⟶ S
  target_eq : stdSimplex.δ 0 ≫ long = stdSimplex.δ 0 ≫ g
  base_last : stdSimplex.δ 0 ≫ base = g ≫ p
  base_long : stdSimplex.δ 1 ≫ base = long ≫ p

variable {p : X ⟶ S} {g : Δ[1] ⟶ X} (b : Boundary p g)

/-- Postcompose the cone over the target vertex, with the canonical reassociation. -/
abbrev postAtTarget (g : Δ[1] ⟶ X) (p : X ⟶ S) :=
  leftJoinExtensionsPostcomp (stdSimplex.δ 0 ≫ g) p ≫
    (leftJoinExtensionsAssocIso (stdSimplex.δ (0 : Fin 2)) g p).hom
/-- Restrict a base cone to the target vertex of the base edge. -/
abbrev restrictInBase (g : Δ[1] ⟶ X) (p : X ⟶ S) := leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) (g ≫ p)
/-- The cone on the target vertex represented by the specified long edge. -/
def longVertex : Δ[0] ⟶ leftJoinExtensions (stdSimplex.δ 0 ≫ g) :=
  pack b.long (by rw [← Category.assoc, inr₀, b.target_eq])
/-- The cone on the base edge represented by the specified base triangle. -/
def baseVertex : Δ[0] ⟶ leftJoinExtensions (g ≫ p) :=
  pack b.base (by rw [← Category.assoc, inr₁, b.base_last])

/-- The point `(f,c)` of the target of the original Cartesian comparison. -/
def point : Δ[0] ⟶ pullback (postAtTarget g p) (restrictInBase g p) := pullback.lift (longVertex b) (baseVertex b) (by
  apply read_injective
  have h : read (longVertex b ≫ postAtTarget g p) = read (longVertex b) ≫ p := by
    simp only [read, SSet.yonedaEquiv_comp, Category.assoc]
    change _ ≫ (((SSet.yonedaEquiv (longVertex b)).right ≫ p) ≫ 𝟙 S) = _
    rw [Category.comp_id]
  rw [h, read_restrict, longVertex, baseVertex, read_pack, read_pack, b.base_long])

/-- The terminal-endpoint slice comparison of HTT 2.4.1.1. -/
abbrev comparison (g : Δ[1] ⟶ X) (p : X ⟶ S) := leftJoinExtensionsRelativeComparison (stdSimplex.δ (0 : Fin 2)) g p

/-- The strict slice fiber of choices over the specified two faces and base simplex. -/
abbrev Choices := pullback (comparison g p) (point b)

/-- A vertex of the slice over `g` maps to the prescribed point exactly when its
long face and base agree with the supplied ones. Its last face is already fixed by the slice. -/
theorem over_point_iff (v : Δ[0] ⟶ leftJoinExtensions g) : v ≫ comparison g p = point b ↔
    stdSimplex.δ 1 ≫ read v = b.long ∧ read v ≫ p = b.base := by
  have h₁ : read (v ≫ leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) g) = stdSimplex.δ 1 ≫ read v :=
    read_restrict v
  have h₂ : read (v ≫ leftJoinExtensionsPostcomp g p) = read v ≫ p := read_post ..
  have h₃ : read (longVertex b) = b.long := read_pack ..
  have h₄ : read (baseVertex b) = b.base := read_pack ..
  constructor
  · intro h
    have a := congrArg (· ≫ pullback.fst (postAtTarget g p) (restrictInBase g p)) h
    have d := congrArg (· ≫ pullback.snd (postAtTarget g p) (restrictInBase g p)) h
    simp only [comparison, Category.assoc, leftJoinExtensionsRelativeComparison_fst, point, pullback.lift_fst] at a
    simp only [comparison, Category.assoc, leftJoinExtensionsRelativeComparison_snd, point, pullback.lift_snd] at d
    exact ⟨h₁.symm.trans ((congrArg read a).trans h₃), h₂.symm.trans ((congrArg read d).trans h₄)⟩
  · intro ⟨a, d⟩
    apply pullback.hom_ext
    · simp only [comparison, Category.assoc, leftJoinExtensionsRelativeComparison_fst, point, pullback.lift_fst]
      exact read_injective _ (h₁.trans (a.trans h₃.symm))
    · simp only [comparison, Category.assoc, leftJoinExtensionsRelativeComparison_snd, point, pullback.lift_snd]
      exact read_injective _ (h₂.trans (d.trans h₄.symm))

/-- The original triangle maps, with no existential quotient or choice. -/
abbrev Triangles := {t : Δ[2] ⟶ X // stdSimplex.δ 0 ≫ t = g ∧ stdSimplex.δ 1 ≫ t = b.long ∧ t ≫ p = b.base}

theorem vertex_over (a : Δ[0] ⟶ Choices b) :
    (a ≫ pullback.fst (comparison g p) (point b)) ≫ comparison g p = point b := by
  calc
    _ = (a ≫ pullback.snd (comparison g p) (point b)) ≫ point b :=
      (Category.assoc ..).trans ((congrArg (a ≫ ·) pullback.condition).trans (Category.assoc ..).symm)
    _ = _ := ((stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 (Δ[0] : SSet.{u}))) =≫ point b).trans (Category.id_comp _)

/-- Vertices of the strict fiber classify the actual prescribed triangles, in both directions. -/
def vertexEquiv : (Δ[0] ⟶ Choices b) ≃ Triangles b where
  toFun a := ⟨_, read_last _, (over_point_iff b _).1 (vertex_over b a)⟩
  invFun t :=
    let v : Δ[0] ⟶ leftJoinExtensions g := pack t.val (by rw [← Category.assoc, inr₁, t.property.1])
    have hv : read v = t.val := read_pack ..
    have h := (over_point_iff b v).2 (hv.symm ▸ t.property.2)
    pullback.lift v (𝟙 _) (h.trans (Category.id_comp _).symm)
  left_inv a := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]; exact read_injective _ (read_pack ..)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv t := by apply Subtype.ext; simp only [pullback.lift_fst, read_pack]

/-- The same classification on actual degree-zero simplices. -/
def simplexEquiv : (Choices b) _⦋0⦌ ≃ Triangles b := SSet.yonedaEquiv.symm.trans (vertexEquiv b)

/-- Reading a classified vertex forgets only its membership in the strict fiber. -/
theorem vertexEquiv_val (a : Δ[0] ⟶ Choices b) :
    (vertexEquiv b a).val = read (a ≫ pullback.fst (comparison g p) (point b)) := rfl

/-- Pulling back the terminal-endpoint comparison retains its full lifting property. -/
theorem choices_rlp (hg : IsCartesianEdge p g) :
    (monomorphisms SSet.{u}).rlp (pullback.snd (comparison g p) (point b)) :=
  (monomorphisms SSet.{u}).rlp.pullback_snd _ _ hg

/-- Any family already specified on a simplicial subset extends while the prescribed
triangle below it and the two lifted edges stay fixed. -/
theorem extend (hg : IsCartesianEdge p g) {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (a : A ⟶ Choices b) :
    ∃ d : B ⟶ Choices b, i ≫ d = a := by
  let s : CommSq a i (pullback.snd (comparison g p) (point b)) (stdSimplex.isTerminalObj₀.from B) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let _ : HasLiftingProperty i (pullback.snd (comparison g p) (point b)) := choices_rlp b hg i inferInstance
  exact ⟨s.lift, s.fac_left⟩

/-- A factorization through the supplied Cartesian edge over the supplied triangle. -/
theorem exists_triangle (hg : IsCartesianEdge p g) : ∃ t : Δ[2] ⟶ X,
    stdSimplex.δ 0 ≫ t = g ∧ stdSimplex.δ 1 ≫ t = b.long ∧ t ≫ p = b.base := by
  obtain ⟨a, _⟩ := extend b hg (initial.to (Δ[0] : SSet.{u})) (initial.to _)
  exact ⟨_, (vertexEquiv b a).property⟩

/-- Factoring through a prescribed edge with the same image uses `s₀`, not `s₁`. -/
theorem exists_sourceDegenerate (p : X ⟶ S) (g f : Δ[1] ⟶ X) (hg : IsCartesianEdge p g)
    (tgt : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g) (same : g ≫ p = f ≫ p) :
    ∃ t : Δ[2] ⟶ X, stdSimplex.δ 0 ≫ t = g ∧ stdSimplex.δ 1 ≫ t = f ∧ t ≫ p = stdSimplex.σ 0 ≫ f ≫ p := by
  have h (i : Fin 2) : stdSimplex.δ.{u} i.castSucc ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
    change stdSimplex.map _ ≫ stdSimplex.map _ = _
    have eq : SimplexCategory.δ i.castSucc ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
      fin_cases i <;> decide
    rw [← Functor.map_comp, eq]
    exact stdSimplex.map_id _
  have h₀ : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := h 0
  have h₁ : stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := h 1
  apply exists_triangle (b := ⟨f, _, tgt, ?_, ?_⟩) hg
  · rw [← Category.assoc, h₀, Category.id_comp, same]
  · rw [← Category.assoc, h₁, Category.id_comp]

end LeanFormalizations.Quasicategories.CartesianTriangle
