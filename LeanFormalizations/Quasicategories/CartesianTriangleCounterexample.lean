module

public import LeanFormalizations.Quasicategories.CartesianLastOuterHorn

/-!
# A counterexample to Cartesian triangle cancellation over an arbitrary base

Inside the standard three-simplex, let the domain be the union of the face
on vertices 1, 2, 3 and the edge 0, 2. The base is the union of the faces on
vertices 1, 2, 3 and 0, 1, 2. The inclusion is an inner fibration.

In the triangle on vertices 1, 2, 3, the edges 2 to 3 and 1 to 3 are
cartesian. Any simplex of the base that uses vertex 3 already belongs to
the domain. The edge 1 to 2 fails the marked last outer two-horn over the
triangle on vertices 0, 1, 2.

This gives a test of the arbitrary-base hypotheses in the pinned text of
[HTT Proposition 2.4.1.7](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L105-L133).
-/

public section

open CategoryTheory MorphismProperty Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

private abbrev triangleVertices : Finset (Fin 4) := {1, 2, 3}
private abbrev addedTriangleVertices : Finset (Fin 4) := {0, 1, 2}
private abbrev extraEdgeVertices : Finset (Fin 4) := {0, 2}

private abbrev X : (Δ[3] : SSet.{0}).Subcomplex := stdSimplex.face triangleVertices ⊔ stdSimplex.face extraEdgeVertices
private abbrev Y : (Δ[3] : SSet.{0}).Subcomplex := stdSimplex.face triangleVertices ⊔ stdSimplex.face addedTriangleVertices

private theorem hXY : X ≤ Y := by
  apply sup_le_sup le_rfl
  rw [stdSimplex.face_le_face_iff]
  decide

private abbrev q : (X : SSet.{0}) ⟶ Y := Subcomplex.homOfLE hXY

private theorem mem_domain_iff {n : ℕ} (t : (Δ[3] : SSet.{0}) _⦋n⦌) :
    t ∈ X.obj (op ⦋n⦌) ↔
      (∀ j : Fin (n + 1), t j ∈ triangleVertices) ∨ (∀ j : Fin (n + 1), t j ∈ extraEdgeVertices) := by
  change t ∈ (stdSimplex.face triangleVertices).obj _ ∪ (stdSimplex.face extraEdgeVertices).obj _ ↔ _
  simp only [Set.mem_union, stdSimplex.mem_face_iff]

private theorem mem_base_iff {n : ℕ} (t : (Δ[3] : SSet.{0}) _⦋n⦌) :
    t ∈ Y.obj (op ⦋n⦌) ↔
      (∀ j : Fin (n + 1), t j ∈ triangleVertices) ∨ (∀ j : Fin (n + 1), t j ∈ addedTriangleVertices) := by
  change t ∈ (stdSimplex.face triangleVertices).obj _ ∪ (stdSimplex.face addedTriangleVertices).obj _ ↔ _
  simp only [Set.mem_union, stdSimplex.mem_face_iff]

private theorem mem_domain_of_uses_three {n : ℕ} {t : (Δ[3] : SSet.{0}) _⦋n⦌}
    (ht : t ∈ Y.obj (op ⦋n⦌)) (i : Fin (n + 1)) (hi : t i = 3) :
    t ∈ X.obj (op ⦋n⦌) := by
  apply (mem_domain_iff t).2
  rcases (mem_base_iff t).1 ht with hσ | hτ
  · exact Or.inl hσ
  · exfalso
    have hh := hτ i
    rw [hi] at hh
    exact (by decide : (3 : Fin 4) ∉ addedTriangleVertices) hh

private theorem not_mem_domain_of_visits_zero_one {n : ℕ} {t : (Δ[3] : SSet.{0}) _⦋n⦌}
    {z o : Fin (n + 1)} (hz : t z = 0) (ho : t o = 1) :
    t ∉ X.obj (op ⦋n⦌) := by
  intro h
  rcases (mem_domain_iff t).1 h with hσ | hd
  · have hh := hσ z
    rw [hz] at hh
    exact (by decide : (0 : Fin 4) ∉ triangleVertices) hh
  · have hh := hd o
    rw [ho] at hh
    exact (by decide : (1 : Fin 4) ∉ extraEdgeVertices) hh

private theorem visits_zero_one_of_not_mem_domain {n : ℕ} {t : (Δ[3] : SSet.{0}) _⦋n⦌}
    (hy : t ∈ Y.obj (op ⦋n⦌)) (hx : t ∉ X.obj (op ⦋n⦌)) :
    (∃ z : Fin (n + 1), t z = 0) ∧ (∃ o : Fin (n + 1), t o = 1) := by
  rcases (mem_base_iff t).1 hy with hσ | hτ
  · exact (hx ((mem_domain_iff t).2 (Or.inl hσ))).elim
  · constructor
    · by_contra hz
      push Not at hz
      apply hx
      apply (mem_domain_iff t).2
      left
      intro j
      have hσ : ∀ x : Fin 4, x ∈ addedTriangleVertices → x ≠ 0 → x ∈ triangleVertices := by decide
      exact hσ (t j) (hτ j) (hz j)
    · by_contra ho
      push Not at ho
      apply hx
      apply (mem_domain_iff t).2
      right
      intro j
      have hd : ∀ x : Fin 4, x ∈ addedTriangleVertices → x ≠ 1 → x ∈ extraEdgeVertices := by decide
      exact hd (t j) (hτ j) (ho j)

private theorem ambient_mem {n : ℕ} (b : (Δ[n] : SSet.{0}) ⟶ Y) :
    SSet.yonedaEquiv (b ≫ Y.ι) ∈ Y.obj (op ⦋n⦌) := by
  rw [SSet.yonedaEquiv_comp]
  exact (SSet.yonedaEquiv b).property

private theorem lifts_of_ambient_mem {n : ℕ} {H : SSet.{0}}
    {i : H ⟶ Δ[n]} {a : H ⟶ X} {b : (Δ[n] : SSet.{0}) ⟶ Y}
    (sq : CommSq a i q b) (hx : SSet.yonedaEquiv (b ≫ Y.ι) ∈ X.obj (op ⦋n⦌)) :
    sq.HasLift := by
  have hRange : Subcomplex.range (b ≫ Y.ι) ≤ X := by
    rwa [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  let l := X.lift (b ≫ Y.ι) hRange
  have hl : l ≫ q = b := by
    apply (cancel_mono Y.ι).1
    rw [Category.assoc, Subcomplex.homOfLE_ι]
    exact Subcomplex.lift_ι _ _
  exact ⟨⟨⟨l, (cancel_mono q).1 (by rw [Category.assoc, hl]; exact sq.w.symm), hl⟩⟩⟩

private theorem face_mem_of_square {n : ℕ} {k : Fin (n + 2)}
    {a : (Λ[n + 1, k] : SSet.{0}) ⟶ X} {b : (Δ[n + 1] : SSet.{0}) ⟶ Y}
    (sq : CommSq a Λ[n + 1, k].ι q b)
    (j : Fin (n + 2)) (hj : j ≠ k) :
    (Δ[3] : SSet.{0}).δ j (SSet.yonedaEquiv (b ≫ Y.ι)) ∈ X.obj (op ⦋n⦌) := by
  have hs : stdSimplex.δ j ≫ b ≫ Y.ι = (horn.ι k j hj ≫ a) ≫ X.ι := by
    rw [← horn.ι_ι k j hj, Category.assoc, ← Category.assoc (horn (n + 1) k).ι b,
      ← sq.w, Category.assoc, Subcomplex.homOfLE_ι, Category.assoc]
  rw [← stdSimplex.yonedaEquiv_δ_comp, hs, SSet.yonedaEquiv_comp]
  exact (SSet.yonedaEquiv (horn.ι k j hj ≫ a)).property

private theorem retained_face_visits_zero_one {n : ℕ} (k : Fin (n + 2))
    (hk₀ : 0 < k) (hkTop : k < Fin.last (n + 1))
    (t : (Δ[3] : SSet.{0}) _⦋n + 1⦌) (z o : Fin (n + 2))
    (hz : t z = 0) (ho : t o = 1) :
    ∃ j : Fin (n + 2), j ≠ k ∧
      ∃ x y : Fin (n + 1), t (j.succAbove x) = 0 ∧ t (j.succAbove y) = 1 := by
  cases n with
  | zero =>
    have a : 0 < k.val := hk₀
    have b : k.val < 1 := hkTop
    omega
  | succ n =>
    cases n with
    | zero =>
      have hk : k = (1 : Fin 3) := by
        have a : 0 < k.val := hk₀
        have b : k.val < 2 := hkTop
        exact Fin.ext (by change k.val = 1; omega)
      have hmono : Monotone t := (stdSimplex.objEquiv t).toOrderHom.monotone
      have hz₀ : t 0 = 0 := by
        apply Fin.ext
        have hle : (t 0).val ≤ (t z).val := hmono (Fin.zero_le z)
        rw [hz] at hle
        exact Nat.eq_zero_of_le_zero hle
      have ho₀ : o ≠ 0 := by
        intro h
        subst o
        rw [hz₀] at ho
        contradiction
      have hm : t 1 ≤ 1 := by
        have hle : (1 : Fin 3) ≤ o := by
          have hp : 0 < o.val := Fin.pos_iff_ne_zero.2 ho₀
          exact hp
        simpa only [ho] using hmono hle
      by_cases hm₀ : t 1 = 0
      · have ho₂ : t 2 = 1 := by
          fin_cases o
          · exact (ho₀ rfl).elim
          · exact (Fin.zero_ne_one (hm₀.symm.trans ho)).elim
          · exact ho
        exact ⟨0, by simp [hk], 0, 1, hm₀, ho₂⟩
      · have hm₁ : t 1 = 1 := by
          apply le_antisymm hm
          have hp : 0 < (t 1).val := Fin.pos_iff_ne_zero.2 hm₀
          exact hp
        exact ⟨2, by simp [hk], 0, 1, hz₀, hm₁⟩
    | succ n =>
      let avoid : Finset (Fin (n + 2 + 2)) := {k, z, o}
      have hc : avoid.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      have hex : ∃ j : Fin (n + 2 + 2), j ∉ avoid := by
        by_contra! hh
        have hf : (Finset.univ : Finset (Fin (n + 2 + 2))) ⊆ avoid := fun x _ ↦ hh x
        have he := Finset.card_le_card hf
        rw [Finset.card_univ, Fintype.card_fin] at he
        omega
      obtain ⟨j, hj⟩ := hex
      have hn : j ≠ k ∧ j ≠ z ∧ j ≠ o := by
        simpa only [avoid, Finset.mem_insert, Finset.mem_singleton, not_or] using hj
      obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hn.2.1.symm
      obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hn.2.2.symm
      exact ⟨j, hn.1, x, y, (congrArg t hx).trans hz, (congrArg t hy).trans ho⟩

private theorem q_inner : innerFibrations q := by
  rintro _ _ _ @⟨n, k, hk₀, hkTop⟩
  constructor
  intro a b sq
  apply lifts_of_ambient_mem sq
  by_contra hx
  let t := SSet.yonedaEquiv (b ≫ LeanFormalizations.Quasicategories.Y.ι)
  obtain ⟨⟨z, hz⟩, ⟨o, ho⟩⟩ := visits_zero_one_of_not_mem_domain (ambient_mem b) hx
  obtain ⟨j, hj, x, y, hx, hy⟩ := retained_face_visits_zero_one k hk₀ hkTop t z o hz ho
  apply not_mem_domain_of_visits_zero_one (z := x) (o := y) (t := (Δ[3] : SSet.{0}).δ j t)
  · rw [stdSimplex.δ_apply]
    exact hx
  · rw [stdSimplex.δ_apply]
    exact hy
  · exact face_mem_of_square sq j hj

private theorem isCartesianEdge_of_target_three (e : (Δ[1] : SSet.{0}) ⟶ X)
    (he : (SSet.yonedaEquiv (e ≫ X.ι)) 1 = 3) : IsCartesianEdge q e := by
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn q e).2
  intro n d b sq hd
  apply lifts_of_ambient_mem sq
  let m := SimplexCategory.mkOfLe (Fin.last (0 + n + 1)).castSucc
    (Fin.last (0 + n + 2)) (Fin.le_last _)
  have hb : stdSimplex.map m ≫ b ≫ Y.ι = e ≫ X.ι := by
    rw [← lastOuterHornFinalEdge_comp_inclusion n, Category.assoc,
      ← Category.assoc ((horn (0 + n + 2) (Fin.last (0 + n + 2))).ι) b Y.ι,
      ← sq.w, Category.assoc d q Y.ι, Subcomplex.homOfLE_ι, ← Category.assoc, hd]
  refine mem_domain_of_uses_three (ambient_mem b) (Fin.last (0 + n + 2)) ?_
  have hv := congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ Δ[3] => (SSet.yonedaEquiv f) (1 : Fin 2)) hb
  rw [← SSet.yonedaEquiv_naturality] at hv
  exact hv.trans he

private abbrev σ : (Δ[2] : SSet.{0}) ⟶ Δ[3] := stdSimplex.δ (0 : Fin 4)

private theorem σ_eval (i : Fin 3) : (SSet.yonedaEquiv σ) i = i.succ := by
  rw [show σ = stdSimplex.{0}.map (SimplexCategory.δ (0 : Fin 4)) from rfl, SSet.yonedaEquiv_map]
  rfl

private theorem σ_in_X : Subcomplex.range σ ≤ X := by
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  apply (mem_domain_iff _).2
  left
  intro j
  rw [σ_eval]
  fin_cases j <;> decide

private noncomputable abbrev σX : (Δ[2] : SSet.{0}) ⟶ X :=
  X.lift σ σ_in_X

private noncomputable abbrev e01 : (Δ[1] : SSet.{0}) ⟶ X := stdSimplex.δ (2 : Fin 3) ≫ σX
private noncomputable abbrev e12 : (Δ[1] : SSet.{0}) ⟶ X := stdSimplex.δ (0 : Fin 3) ≫ σX
private noncomputable abbrev e02 : (Δ[1] : SSet.{0}) ⟶ X := stdSimplex.δ (1 : Fin 3) ≫ σX

private theorem e12_marked : IsCartesianEdge q e12 := by
  apply isCartesianEdge_of_target_three
  change (SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 3) ≫ σX) ≫ X.ι)) 1 = 3
  rw [Category.assoc, Subcomplex.lift_ι, stdSimplex.yonedaEquiv_δ_comp,
    stdSimplex.δ_apply, σ_eval]
  decide

private theorem e02_marked : IsCartesianEdge q e02 := by
  apply isCartesianEdge_of_target_three
  change (SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 3) ≫ σX) ≫ X.ι)) 1 = 3
  rw [Category.assoc, Subcomplex.lift_ι, stdSimplex.yonedaEquiv_δ_comp,
    stdSimplex.δ_apply, σ_eval]
  decide

private abbrev τ : (Δ[2] : SSet.{0}) ⟶ Δ[3] := stdSimplex.δ (3 : Fin 4)

private theorem τ_eval (i : Fin 3) : (SSet.yonedaEquiv τ) i = i.castSucc := by
  rw [show τ = stdSimplex.{0}.map (SimplexCategory.δ (3 : Fin 4)) from rfl, SSet.yonedaEquiv_map]
  fin_cases i <;> decide

private theorem τ_in_Y : Subcomplex.range τ ≤ Y := by
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  apply (mem_base_iff _).2
  right
  intro j
  rw [τ_eval]
  fin_cases j <;> decide

private theorem τ_not_in_X : SSet.yonedaEquiv τ ∉ X.obj (op ⦋2⦌) :=
  not_mem_domain_of_visits_zero_one (z := 0) (o := 1) (τ_eval 0) (τ_eval 1)

private noncomputable abbrev τY : (Δ[2] : SSet.{0}) ⟶ Y :=
  Y.lift τ τ_in_Y

private abbrev long02 : (Δ[1] : SSet.{0}) ⟶ Δ[3] := stdSimplex.δ (1 : Fin 3) ≫ τ

private theorem long02_in_X : Subcomplex.range long02 ≤ X := by
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  apply (mem_domain_iff _).2
  right
  intro j
  change (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ τ)) j ∈ extraEdgeVertices
  rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply, τ_eval]
  fin_cases j <;> decide

private noncomputable abbrev longX : (Δ[1] : SSet.{0}) ⟶ X :=
  X.lift long02 long02_in_X

private theorem e01_X_eq_τ₀ : e01 ≫ X.ι = stdSimplex.δ (0 : Fin 3) ≫ τ := by
  change (stdSimplex.δ (2 : Fin 3) ≫ σX) ≫ X.ι = _
  rw [Category.assoc, Subcomplex.lift_ι]
  change stdSimplex.{0}.map (SimplexCategory.δ (2 : Fin 3)) ≫
    stdSimplex.map (SimplexCategory.δ (0 : Fin 4)) =
    stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.δ (3 : Fin 4))
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg stdSimplex.map
  ext i : 3
  fin_cases i <;> decide

private theorem ends_at_two :
    stdSimplex.δ (0 : Fin 2) ≫ longX = stdSimplex.δ (0 : Fin 2) ≫ e01 := by
  apply (cancel_mono X.ι).1
  rw [Category.assoc, Category.assoc, Subcomplex.lift_ι, e01_X_eq_τ₀]
  change stdSimplex.{0}.map (SimplexCategory.δ (0 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ τ =
    stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ τ
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2

private theorem e01_not_marked : ¬ IsCartesianEdge q e01 := by
  intro h
  obtain ⟨a, h₁, h₀⟩ := horn₂₂.isPushout.exists_desc longX e01 ends_at_two
  have sq : CommSq a Λ[2, (2 : Fin 3)].ι q τY := ⟨by
    apply (cancel_mono Y.ι).1
    rw [Category.assoc, Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι]
    apply horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, h₁, ← Category.assoc, horn.ι_ι, Subcomplex.lift_ι]
    · rw [← Category.assoc, h₀, ← Category.assoc, horn.ι_ι, e01_X_eq_τ₀]⟩
  have hm : lastOuterHornFinalEdge 0 ≫ a = e01 := by
    rw [lastOuterHornFinalEdge_zero_eq, h₀]
  obtain ⟨l⟩ : Nonempty sq.LiftStruct :=
    ((isCartesianEdge_iff_hasLift_lastOuterHorn q e01).1 h 0 sq hm).exists_lift
  have he : l.l ≫ X.ι = τ := by
    rw [← Subcomplex.homOfLE_ι hXY, ← Category.assoc, l.fac_right, Subcomplex.lift_ι]
  apply τ_not_in_X
  rw [← he, SSet.yonedaEquiv_comp]
  exact (SSet.yonedaEquiv l.l).property

/-- There is a monomorphic inner fibration whose triangle has cartesian
second and composite edges and a non-cartesian first edge. -/
theorem exists_innerFibration_cartesian_triangle_cancellation_counterexample :
    ∃ (A B : SSet.{0}) (p : A ⟶ B) (s : (Δ[2] : SSet.{0}) ⟶ A),
      Mono p ∧ innerFibrations p ∧
      IsCartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ s) ∧
      IsCartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ s) ∧
      ¬ IsCartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ s) :=
  ⟨X, Y, q, σX, inferInstance, q_inner, e12_marked, e02_marked, e01_not_marked⟩

end LeanFormalizations.Quasicategories
