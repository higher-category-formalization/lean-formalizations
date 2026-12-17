module

public import LeanFormalizations.Quasicategories.FinalObjects
public import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Embedding and finality of actual right simplicial cones

A mono on the old factor and separation of its vertices from the apex
detect a mono of the actual right cone, without fibrancy assumptions.
The apex is final in the cone and in its monic image.
The ordered cut detects the apex block, and the monic base projection
recovers the remaining simplex. This supplies the cone embedding step
of HTT Proposition 5.3.1.18 (April 2017, printed p. 386).
[Proof handoff by Keima Akasaka](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2006).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory SSet

noncomputable section

/-- The canonical two-color map of a right cone, computed by the actual join
cut comparison. -/
private def rightConeColor (L : SSet.{u}) : simplicialJoin L Δ[0] ⟶ Δ[1] :=
  color L Δ[0]

/-- The actual degreewise split: once the cone color and a projection which
is monic on the old factor are known, the cone simplex is determined. -/
private theorem rightCone_simplex_eq_of_color_eq_of_proj_eq {L C : SSet.{u}} {m : ℕ}
    (i : L ⟶ C) [Mono i] (v : simplicialJoin L Δ[0] ⟶ C)
    (hi : simplicialJoinInl L Δ[0] ≫ v = i)
    {σ τ : (Δ[m] : SSet.{u}) ⟶ simplicialJoin L Δ[0]}
    (hc : σ ≫ rightConeColor L = τ ≫ rightConeColor L)
    (hv : σ ≫ v = τ ≫ v) : σ = τ := by
  apply sameColor_induction (fun k a b ↦ a ≫ v = b ≫ v → a = b) _ _ _ σ τ hc hv
  · intro k x x' he
    have hx : x = x' := (cancel_mono i).1 (by simpa only [Category.assoc, hi] using he)
    rw [hx]
  · intro k y y' _
    rw [stdSimplex.isTerminalObj₀.hom_ext y y']
  · intro k l x x' y y' he
    have h := congrArg (fun a ↦ stdSimplex.map (inl' ⦋k⦌ ⦋l⦌) ≫ a) he
    have hl₁ : stdSimplex.map (inl' ⦋k⦌ ⦋l⦌) ≫ (splice x y ≫ v) = x ≫ i := by
      rw [← Category.assoc, splice_left, Category.assoc, hi]
    have hl₂ : stdSimplex.map (inl' ⦋k⦌ ⦋l⦌) ≫ (splice x' y' ≫ v) = x' ≫ i := by
      rw [← Category.assoc, splice_left, Category.assoc, hi]
    have hx : x = x' := (cancel_mono i).1 (hl₁.symm.trans (h.trans hl₂))
    rw [hx, stdSimplex.isTerminalObj₀.hom_ext y y']

private theorem coneVertexCases {L : SSet.{u}} (z : (Δ[0] : SSet.{u}) ⟶ simplicialJoin L Δ[0]) :
    (∃ a : (Δ[0] : SSet.{u}) ⟶ L, z = a ≫ simplicialJoinInl L Δ[0]) ∨
    (∃ a : (Δ[0] : SSet.{u}) ⟶ Δ[0], z = a ≫ simplicialJoinInr L Δ[0]) := by
  let i := stdSimplex.obj₀Equiv (SSet.yonedaEquiv (z ≫ color L Δ[0]))
  have h : z ≫ color L Δ[0] = endpoint Δ[0] i := by
    apply SSet.yonedaEquiv.injective
    unfold endpoint
    rw [SSet.yonedaEquiv_const]
    exact (Equiv.symm_apply_apply _ _).symm
  have hi : i = 0 ∨ i = 1 := by
    have hi' : i.val = 0 ∨ i.val = 1 := by
      have hb := i.isLt
      omega
    exact hi'.imp Fin.ext Fin.ext
  rcases hi with e | e <;> rw [e] at h
  · exact Or.inl ((pure_simplex z).1 h)
  · exact Or.inr ((pure_simplex z).2 h)

private theorem standardOne_map_ext_vertices {n : ℕ} {a b : (Δ[n] : SSet.{u}) ⟶ Δ[1]}
    (h : ∀ k : Fin (n + 1), stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k) ≫ a =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k) ≫ b) : a = b := by
  obtain ⟨a, rfl⟩ := stdSimplex.map_surjective a
  obtain ⟨b, rfl⟩ := stdSimplex.map_surjective b
  apply congrArg (fun x : ⦋n⦌ ⟶ ⦋1⦌ ↦ stdSimplex.map x)
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  have hx := h i
  rw [← stdSimplex.map_comp, ← stdSimplex.map_comp] at hx
  exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) (stdSimplex.map_injective hx)

/-- For a vertex label that has one fresh value exactly on the apex,
equality of label functions after two simplices forces equality of colors. -/
private theorem rightCone_color_eq_of_separated_labels {L : SSet.{u}} {D : Type u} {n : ℕ}
    (label : (simplicialJoin L Δ[0]).obj (op ⦋0⦌) → D) (tag : D)
    (hL : ∀ a : L _⦋0⦌, label ((simplicialJoinInl L Δ[0]).app (op ⦋0⦌) a) ≠ tag)
    (hR : ∀ a : (Δ[0] : SSet.{u}) _⦋0⦌,
      label ((simplicialJoinInr L Δ[0]).app (op ⦋0⦌) a) = tag)
    {σ τ : (Δ[n] : SSet.{u}) ⟶ simplicialJoin L Δ[0]}
    (h : ∀ i : Δ[n] _⦋0⦌, label (σ.app (op ⦋0⦌) i) =
      label (τ.app (op ⦋0⦌) i)) :
    σ ≫ rightConeColor L = τ ≫ rightConeColor L := by
  apply standardOne_map_ext_vertices
  intro i
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
  rw [← Category.assoc, ← Category.assoc]
  change (v ≫ σ) ≫ color L Δ[0] = (v ≫ τ) ≫ color L Δ[0]
  have hv : label (SSet.yonedaEquiv (v ≫ σ)) = label (SSet.yonedaEquiv (v ≫ τ)) := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    exact h (SSet.yonedaEquiv v)
  rcases coneVertexCases (v ≫ σ) with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases coneVertexCases (v ≫ τ) with ⟨b, hb⟩ | ⟨b, hb⟩
  · rw [ha, hb, Category.assoc, Category.assoc, inl_color, pre_endpoint, pre_endpoint]
  · rw [ha, hb, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, hR] at hv
    exact (hL _ hv).elim
  · rw [ha, hb, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, hR] at hv
    exact (hL _ hv.symm).elim
  · rw [ha, hb, Category.assoc, Category.assoc,inr_color, pre_endpoint,pre_endpoint]

/-- For the actual right cone, the marked vertex observation and the
old-factor inclusion witness a mono, without requiring the first
projection on the whole cone to be monic. -/
theorem rightCone_mono_of_separated_labels {L C T : SSet.{u}} {D : Type u}
    (q : simplicialJoin L Δ[0] ⟶ T) (v : T ⟶ C) (i : L ⟶ C) [Mono i]
    (hi : simplicialJoinInl L Δ[0] ≫ q ≫ v = i)
    (label : T _⦋0⦌ → D) (tag : D)
    (hL : ∀ a : L _⦋0⦌,
      label (q.app (op ⦋0⦌) ((simplicialJoinInl L Δ[0]).app (op ⦋0⦌) a)) ≠ tag)
    (hR : ∀ a : (Δ[0] : SSet.{u}) _⦋0⦌,
      label (q.app (op ⦋0⦌) ((simplicialJoinInr L Δ[0]).app (op ⦋0⦌) a)) = tag) :
    Mono q := by
  apply (NatTrans.mono_iff_mono_app _).2
  rintro ⟨⟨n⟩⟩
  apply (mono_iff_injective _).2
  intro x y hxy
  obtain ⟨σ, rfl⟩ := SSet.yonedaEquiv.surjective x
  obtain ⟨τ, rfl⟩ := SSet.yonedaEquiv.surjective y
  have hq : σ ≫ q = τ ≫ q := SSet.yonedaEquiv.injective (by
    simpa only [SSet.yonedaEquiv_comp] using hxy)
  have hc : σ ≫ rightConeColor L = τ ≫ rightConeColor L := by
    apply rightCone_color_eq_of_separated_labels
      (fun z ↦ label (q.app (op ⦋0⦌) z)) tag hL hR
    intro z
    exact congrArg label (ConcreteCategory.congr_hom (CC := fun A : Type u ↦ A)
      (congr_app hq (op ⦋0⦌)) z)
  have hv : σ ≫ (q ≫ v) = τ ≫ (q ≫ v) := by
    simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ v) hq
  exact congrArg SSet.yonedaEquiv
    (rightCone_simplex_eq_of_color_eq_of_proj_eq i (q ≫ v) hi hc hv)

/-- The old and apex 0-simplices of the actual right cone are disjoint. -/
theorem rightCone_apex_not_old (L : SSet.{u})
    (a : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (simplicialJoinInr L Δ[0]).app (op ⦋0⦌) a ∉
      Set.range ((simplicialJoinInl L Δ[0]).app (op ⦋0⦌)) := by
  rintro ⟨b, h⟩
  have he : (SSet.const b : (Δ[0] : SSet.{u}) ⟶ L) ≫ simplicialJoinInl L Δ[0] =
      (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫ simplicialJoinInr L Δ[0] :=
    SSet.yonedaEquiv.injective (by simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h)
  have hc := congrArg (fun f ↦ f ≫ color L Δ[0]) he
  rw [Category.assoc, Category.assoc, inl_color, inr_color, pre_endpoint, pre_endpoint] at hc
  exact endpoints_ne 0 hc

/-- The actual right endpoint vertex of the right cone. -/
@[expose] def rightConeApex (X : SSet.{u}) : (simplicialJoin X Δ[0]) _⦋0⦌ :=
  (simplicialJoinInr X Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)


-- Each block of a mixed cut misses a vertex and so lies in the boundary.
private theorem blocks_in_boundary (p q : ℕ) :
    (∃ l : (Δ[p] : SSet.{u}) ⟶ ∂Δ[p + q + 1],
      l ≫ (∂Δ[p + q + 1]).ι = stdSimplex.map (inl' ⦋p⦌ ⦋q⦌)) ∧
    (∃ r : (Δ[q] : SSet.{u}) ⟶ ∂Δ[p + q + 1],
      r ≫ (∂Δ[p + q + 1]).ι = stdSimplex.map (inr' ⦋p⦌ ⦋q⦌)) := by
  constructor
  · refine ⟨Subcomplex.lift _ ?_, Subcomplex.lift_ι _ _⟩
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff,
      SSet.yonedaEquiv_map, mem_boundary_iff_notMem_range]
    exact ⟨Fin.last _, last_notMem_range_inl' p q⟩
  · refine ⟨Subcomplex.lift _ ?_, Subcomplex.lift_ι _ _⟩
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff,
      SSet.yonedaEquiv_map, mem_boundary_iff_notMem_range]
    exact ⟨0, zero_notMem_range_inr' p q⟩

-- A color that uses the apex is either mixed or entirely in the point factor.
private theorem fill_cone_boundary {X : SSet.{u}} {n : ℕ}
    (c : Δ[n] ⟶ simplicialJoin (Δ[0] : SSet.{u}) Δ[0])
    (hc : ∃ v : (Δ[0] : SSet.{u}) ⟶ Δ[n],
      v ≫ c ≫ color Δ[0] Δ[0] = endpoint Δ[0] 1)
    (f : (∂Δ[n] : SSet.{u}) ⟶ simplicialJoin X Δ[0])
    (h : f ≫ color X Δ[0] = (∂Δ[n]).ι ≫ c ≫ color Δ[0] Δ[0]) :
    ∃ g, f = (∂Δ[n]).ι ≫ g := by
  let P := fun (k : ℕ) (a _ : Δ[k] ⟶ simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ↦
    (∃ v : (Δ[0] : SSet.{u}) ⟶ Δ[k],
      v ≫ a ≫ color Δ[0] Δ[0] = endpoint Δ[0] 1) →
    ∀ b : (∂Δ[k] : SSet.{u}) ⟶ simplicialJoin X Δ[0],
      b ≫ color X Δ[0] = (∂Δ[k]).ι ≫ a ≫ color Δ[0] Δ[0] →
      ∃ g, b = (∂Δ[k]).ι ≫ g
  refine sameColor_induction P ?_ ?_ ?_ c c rfl hc f h
  · rintro k a _ ⟨v, hv⟩ b hb
    have he : endpoint (Δ[0] : SSet.{u}) 0 = endpoint Δ[0] 1 := by
      simpa only [Category.assoc, inl_color, pre_endpoint] using hv
    exact (endpoints_ne 0 he).elim
  · intro k a _ _ b hb
    have hb' : b ≫ color X Δ[0] = endpoint (∂Δ[k] : SSet.{u}) 1 := by
      simpa only [Category.assoc, inr_color, pre_endpoint] using hb
    obtain ⟨r, hr⟩ := pure_right b hb'
    exact ⟨a ≫ simplicialJoinInr X Δ[0], by
      rw [hr, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext r _]⟩
  · intro p q a _ b _ _ f hf
    obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := blocks_in_boundary.{u} p q
    exact fill_mixed_of_blocks a b _ l r hl hr f hf

/-- The apex of the actual right cone on any simplicial set is strongly final.
This is the final-vertex step in the enlargement in HTT Proposition 5.3.1.18. -/
theorem isFinal_rightConeApex (X : SSet.{u}) :
    IsFinal (simplicialJoin X Δ[0]) (rightConeApex X) := by
  intro n f hf
  let v : (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1] := SSet.yonedaEquiv.symm (boundaryLastVertex n)
  have hv : v ≫ f = simplicialJoinInr X Δ[0] := by
    apply SSet.yonedaEquiv.injective
    have hpoint : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
    calc
      SSet.yonedaEquiv (v ≫ f) = rightConeApex X := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hf]
      _ = SSet.yonedaEquiv (simplicialJoinInr X Δ[0]) := by
        rw [← Category.id_comp (simplicialJoinInr X Δ[0]), SSet.yonedaEquiv_comp, hpoint]
        rfl
  let F := f ≫ color X Δ[0]
  have hvF : v ≫ F = endpoint Δ[0] 1 := by
    change v ≫ f ≫ color X Δ[0] = _
    rw [← Category.assoc, hv, inr_color]
  have hF : F.app (op ⦋0⦌) (boundaryLastVertex n) = stdSimplex.obj₀Equiv.symm 1 := by
    have he := congrArg SSet.yonedaEquiv hvF
    simpa only [v, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, endpoint,
      SSet.yonedaEquiv_const] using he
  obtain ⟨g, hg⟩ := isFinal_stdSimplexOne_one n F hF
  let c := g ≫ (simplicialJoinStdIso 0 0).inv
  have hc : c ≫ color (Δ[0] : SSet.{u}) Δ[0] = g := by
    simp [c, color_point]
  obtain ⟨q, hq⟩ := fill_cone_boundary c ⟨v ≫ (∂Δ[n + 1]).ι, by
    rw [Category.assoc, hc, hg, hvF]⟩ f (by rw [hc, hg])
  exact ⟨q, hq.symm⟩

/-- A monic image of a right cone has its transported apex as a strongly final vertex. -/
theorem isFinal_rightConeRangeApex {X T : SSet.{u}} (q : simplicialJoin X Δ[0] ⟶ T) [Mono q] :
    IsFinal (Subcomplex.range q)
      ((Subcomplex.toRange q).app (op ⦋0⦌) (rightConeApex X)) :=
  (isFinal_rightConeApex X).map_iso (asIso (Subcomplex.toRange q))

end
end LeanFormalizations.Quasicategories
