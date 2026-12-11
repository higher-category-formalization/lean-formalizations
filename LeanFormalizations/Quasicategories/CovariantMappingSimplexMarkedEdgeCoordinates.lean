module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplexMarking

/-!
# Coordinates of marked edges in covariant mapping simplices

A marked edge over a fixed base edge is determined by a vertex in the
diagram value at its source. Its target is obtained by applying the
diagram transition. This identifies the marked edge used in the
covariant form of the mapping-simplex lemma in
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L488-L496).
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

set_option backward.isDefEq.respectTransparency false in
private noncomputable def markedEdgeAt {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (f : ⦋1⦌ ⟶ ⦋n⦌) (x : (A.obj (f.toOrderHom 0)) _⦋0⦌) :
    {e : (Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex A //
      e ∈ covariantMappingSimplexMarkedEdges A ∧ e ≫ covariantMappingSimplexProjection A = stdSimplex.map f} := by
  refine ⟨SSet.yonedaEquiv.symm ⟨f, (A.obj (f.toOrderHom 0)).σ 0 x⟩, ?_, ?_⟩
  · exact (covariantMappingSimplexMarkedEdges_yonedaEquiv_symm A f _).2
      ((A.obj (f.toOrderHom 0)).σ_mem_degenerate 0 x)
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Vertices at the first endpoint of a base edge classify the marked edges over it. -/
noncomputable def covariantMappingSimplexMarkedEdgeEquiv {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (f : ⦋1⦌ ⟶ ⦋n⦌) :
    (A.obj (f.toOrderHom 0)) _⦋0⦌ ≃
      {e : (Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex A //
        e ∈ covariantMappingSimplexMarkedEdges A ∧ e ≫ covariantMappingSimplexProjection A = stdSimplex.map f} :=
  Equiv.ofBijective (markedEdgeAt A f) (by
    let E : ((Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex A) ≃ (covariantMappingSimplex A) _⦋1⦌ :=
      SSet.yonedaEquiv
    constructor
    · intro x y h
      have hxy : (A.obj (f.toOrderHom 0)).σ 0 x = (A.obj (f.toOrderHom 0)).σ 0 y :=
        eq_of_heq (Sigma.mk.inj_iff.mp (E.symm.injective (congrArg Subtype.val h))).2
      let V := A.obj (f.toOrderHom 0)
      exact (V.δ_comp_σ_self_apply (0 : Fin 1) x).symm.trans
        ((congrArg (V.δ (0 : Fin 2)) hxy).trans (V.δ_comp_σ_self_apply (0 : Fin 1) y))
    · intro e
      generalize hrepr : E e.val = s
      rcases s with ⟨g, z⟩
      have hproj : stdSimplex.objEquiv.symm g = stdSimplex.objEquiv.symm f := by
        have h := congrArg SSet.yonedaEquiv e.property.2
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map] at h
        change (covariantMappingSimplexProjection A).app (op ⦋1⦌) (E e.val) =
          stdSimplex.objEquiv.symm f at h
        rw [hrepr] at h
        exact h
      have hg : g = f := stdSimplex.objEquiv.symm.injective hproj
      subst g
      have he : E.symm ⟨f, z⟩ = e.val := E.injective ((E.apply_symm_apply _).trans hrepr.symm)
      have hz : z ∈ (A.obj (f.toOrderHom 0)).degenerate 1 :=
        (covariantMappingSimplexMarkedEdges_yonedaEquiv_symm A f z).1 (he.symm ▸ e.property.1)
      rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hz
      obtain ⟨i, x, hx⟩ := hz
      have hi : i = 0 := Fin.ext (by omega)
      subst i
      refine ⟨x, Subtype.ext ?_⟩
      change E.symm ⟨f, (A.obj (f.toOrderHom 0)).σ 0 x⟩ = e.val
      rw [hx]
      exact he)

/-- The classified edge is represented by the base edge and the degenerate fiber edge at its source. -/
theorem covariantMappingSimplexMarkedEdgeEquiv_apply_val {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (f : ⦋1⦌ ⟶ ⦋n⦌) (x : (A.obj (f.toOrderHom 0)) _⦋0⦌) :
    (covariantMappingSimplexMarkedEdgeEquiv A f x).val =
      SSet.yonedaEquiv.symm (⟨f, (A.obj (f.toOrderHom 0)).σ 0 x⟩ : (covariantMappingSimplex A) _⦋1⦌) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The source of the classified marked edge is the given vertex in its original diagram value. -/
theorem covariantMappingSimplexMarkedEdgeEquiv_source {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (f : ⦋1⦌ ⟶ ⦋n⦌) (x : (A.obj (f.toOrderHom 0)) _⦋0⦌) :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ (covariantMappingSimplexMarkedEdgeEquiv A f x).val) =
      (⟨SimplexCategory.const ⦋0⦌ ⦋n⦌ (f.toOrderHom 0), x⟩ : (covariantMappingSimplex A) _⦋0⦌) := by
  rw [stdSimplex.yonedaEquiv_δ_comp, covariantMappingSimplexMarkedEdgeEquiv_apply_val, Equiv.apply_symm_apply]
  have hbase : SimplexCategory.δ (1 : Fin 2) ≫ f =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ (f.toOrderHom 0) :=
    SimplexCategory.Hom.ext_zero_left _ _ rfl
  have hm : covariantMappingSimplexFirstVertexMap (SimplexCategory.δ (1 : Fin 2)).op f =
      𝟙 (f.toOrderHom 0) := Subsingleton.elim _ _
  refine Sigma.ext hbase (heq_of_eq ?_)
  change (A.map (covariantMappingSimplexFirstVertexMap (SimplexCategory.δ (1 : Fin 2)).op f)).app (op ⦋0⦌)
      ((A.obj (f.toOrderHom 0)).δ (1 : Fin 2) ((A.obj (f.toOrderHom 0)).σ 0 x)) = x
  rw [hm, A.map_id]
  exact (A.obj (f.toOrderHom 0)).δ_comp_σ_succ_apply (0 : Fin 1) x

set_option backward.isDefEq.respectTransparency false in
/-- The target of the classified marked edge is the image of the given vertex under the diagram map. -/
theorem covariantMappingSimplexMarkedEdgeEquiv_target {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (f : ⦋1⦌ ⟶ ⦋n⦌) (x : (A.obj (f.toOrderHom 0)) _⦋0⦌) :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ (covariantMappingSimplexMarkedEdgeEquiv A f x).val) =
      (⟨SimplexCategory.const ⦋0⦌ ⦋n⦌ (f.toOrderHom 1),
        (A.map (homOfLE (f.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)))).app (op ⦋0⦌) x⟩ :
        (covariantMappingSimplex A) _⦋0⦌) := by
  rw [stdSimplex.yonedaEquiv_δ_comp, covariantMappingSimplexMarkedEdgeEquiv_apply_val, Equiv.apply_symm_apply]
  have hbase : SimplexCategory.δ (0 : Fin 2) ≫ f =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ (f.toOrderHom 1) :=
    SimplexCategory.Hom.ext_zero_left _ _ rfl
  have hm : covariantMappingSimplexFirstVertexMap (SimplexCategory.δ (0 : Fin 2)).op f =
      homOfLE (f.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)) := Subsingleton.elim _ _
  refine Sigma.ext hbase (heq_of_eq ?_)
  change (A.map (covariantMappingSimplexFirstVertexMap (SimplexCategory.δ (0 : Fin 2)).op f)).app (op ⦋0⦌)
      ((A.obj (f.toOrderHom 0)).δ (0 : Fin 2) ((A.obj (f.toOrderHom 0)).σ 0 x)) = _
  rw [hm]
  exact congrArg ((A.map (homOfLE (f.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)))).app (op ⦋0⦌))
    ((A.obj (f.toOrderHom 0)).δ_comp_σ_self_apply (0 : Fin 1) x)

end LeanFormalizations.Quasicategories
