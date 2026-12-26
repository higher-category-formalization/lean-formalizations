module

public import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation
import all LeanFormalizations.Quasicategories.RightHornTerminalPrism
import LeanFormalizations.Quasicategories.CofinalRestriction
import Mathlib.Order.Interval.Finset.Fin

/-!
# The last vertex of a right horn

For `0 < i ≤ n + 1` the inclusion of the last vertex in `Λ[n + 1, i]` is right anodyne
([Cisinski, Lemma 4.4.3, printed p. 155](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=171)).
The clamp used in `RightHornTerminalPrism` preserves the horn and deforms it into the face
on `[i,n + 1]`, fixing that face. Within this face a second clamp moves to the last vertex.
The two right-anodyne inclusions compose. No single edge to the last vertex is assumed.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open CartesianMonoidalCategory (fst)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet
noncomputable section

namespace RightHornVertex

private abbrev tail (n : ℕ) (i : Fin (n + 2)) : (Δ[n + 1] : SSet.{u}).Subcomplex :=
  stdSimplex.face (Finset.Ici i)

private theorem tail_le (n : ℕ) (i : Fin (n + 2)) (hi : 0 < i) : tail.{u} n i ≤ horn (n + 1) i := by
  rintro ⟨⟨m⟩⟩ z hz
  apply (mem_horn_iff_notMem_range _ i).2
  refine ⟨0, hi.ne, ?_⟩
  rintro ⟨j, hj⟩
  have h : i ≤ z j := Finset.mem_Ici.1 ((stdSimplex.mem_face_iff _ z).1 hz j)
  exact (not_le_of_gt hi) (hj ▸ h)

private def tailLast (n : ℕ) (i : Fin (n + 2)) : (tail.{u} n i : SSet) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), (stdSimplex.mem_face_iff _ _).2
    (fun _ ↦ Finset.mem_Ici.2 (Fin.le_last i))⟩

-- The side of the terminal prism maps into the horn for the *whole* homotopy.
private def hornClamp (n : ℕ) (i : Fin (n + 2)) (hi : 0 < i) :
    (Λ[n + 1, i] : SSet.{u}) ⊗ Δ[1] ⟶ Λ[n + 1, i] :=
  let A := horn.{u} (n + 1) i
  Subcomplex.unionProd.ι₂ A terminalFace ≫ Subcomplex.lift _ (range_rightHornPrismClamp n i hi)

private theorem hornClamp_apply (n : ℕ) (i : Fin (n + 2)) (hi : 0 < i) {m : ℕ}
    (z : ((Λ[n + 1, i] : SSet.{u}) ⊗ Δ[1]) _⦋m⦌) (j : Fin (m + 1)) :
    (((hornClamp n i hi).app (op ⦋m⦌) z).val) j =
      if z.2 j = 0 then z.1.val j else max (z.1.val j) i :=
  rightHornPrismClamp_app_apply n i (z.1.val, z.2) j

private def retractToTail (n : ℕ) (i : Fin (n + 2)) (hi : 0 < i) :
    (Λ[n + 1, i] : SSet.{u}) ⟶ tail n i :=
  Subcomplex.lift (SSet.ι₁ ≫ hornClamp n i hi ≫ (horn (n + 1) i).ι) (by
    rintro ⟨⟨m⟩⟩ _ ⟨z, rfl⟩
    apply (stdSimplex.mem_face_iff _ _).2
    intro j
    apply Finset.mem_Ici.2
    change i ≤ max (z.val j) i
    exact le_max_right _ _)

private theorem tail_rightAnodyne (n : ℕ) (i : Fin (n + 2)) (hi : 0 < i) :
    rightAnodyneExtensions (Subcomplex.homOfLE (tail_le.{u} n i hi)) := by
  let s := Subcomplex.homOfLE (tail_le.{u} n i hi)
  apply rightAnodyneExtensions_of_deformation s (retractToTail n i hi) (hornClamp n i hi) (fst _ _)
  · apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply stdSimplex.ext
    intro j
    exact rfl
  · rfl
  · apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply stdSimplex.ext
    intro j
    change ((hornClamp n i hi).app _ ((s ▷ Δ[1]).app _ z)).val j = z.1.val j
    rw [hornClamp_apply]
    change (if z.2 j = 0 then z.1.val j else max (z.1.val j) i) = z.1.val j
    have h : i ≤ z.1.val j := Finset.mem_Ici.1 ((stdSimplex.mem_face_iff _ _).1 z.1.property j)
    simp [max_eq_left h]

private def tailClamp (n : ℕ) (i : Fin (n + 2)) :
    (tail.{u} n i : SSet) ⊗ Δ[1] ⟶ tail n i :=
  Subcomplex.lift ((tail n i).ι ▷ Δ[1] ≫ rightHornPrismClamp n (Fin.last (n + 1))) (by
    rintro ⟨⟨m⟩⟩ _ ⟨z, rfl⟩
    apply (stdSimplex.mem_face_iff _ _).2
    intro j
    apply Finset.mem_Ici.2
    change i ≤ if z.2 j = 0 then z.1.val j else max (z.1.val j) (Fin.last (n + 1))
    have h : i ≤ z.1.val j := Finset.mem_Ici.1 ((stdSimplex.mem_face_iff _ _).1 z.1.property j)
    split_ifs
    · exact h
    · exact h.trans (le_max_left _ _))

private theorem point_rightAnodyne (n : ℕ) (i : Fin (n + 2)) :
    rightAnodyneExtensions (SSet.const (tailLast.{u} n i) : Δ[0] ⟶ _) := by
  let s := (SSet.const (tailLast.{u} n i) : Δ[0] ⟶ _)
  let : Mono s := stdSimplex.isTerminalObj₀.mono_from s
  apply rightAnodyneExtensions_of_deformation s (stdSimplex.isTerminalObj₀.from _)
    (tailClamp n i) (fst _ _)
  · apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply stdSimplex.ext
    intro j
    rfl
  · apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply stdSimplex.ext
    intro j
    change max (z.val j) (Fin.last (n + 1)) = Fin.last (n + 1)
    exact max_eq_right (Fin.le_last _)
  · apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply stdSimplex.ext
    intro j
    change (if z.2 j = 0 then Fin.last (n + 1) else max (Fin.last (n + 1)) (Fin.last (n + 1))) = _
    simp
    rfl

end RightHornVertex

/-- The last vertex as a vertex of the actual horn. Positivity ensures it is present also in dimension one. -/
@[expose] public def rightHornLastVertex (n : ℕ) (i : Fin (n + 2)) (hi : 0 < i) :
    (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), by
    apply (mem_horn_iff_notMem_range _ i).2
    refine ⟨0, hi.ne, ?_⟩
    rintro ⟨a, h⟩
    have e := congrArg Fin.val h
    change n + 1 = 0 at e
    omega⟩

/-- The vertex under the horn inclusion has index `n + 1`, including when `i` is the outermost index. -/
@[reassoc] public theorem rightHornLastVertex_ι (n : ℕ) (i : Fin (n + 2)) (hi : 0 < i) :
    (SSet.const (rightHornLastVertex.{u} n i hi) : Δ[0] ⟶ _) ≫ (horn (n + 1) i).ι =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) := SSet.const_comp _ _

open RightHornVertex in
/-- Cisinski Lemma 4.4.3. -/
public theorem rightAnodyneExtensions_rightHornLastVertex (n : ℕ) (i : Fin (n + 2)) (hi : 0 < i) :
    rightAnodyneExtensions (SSet.const (rightHornLastVertex.{u} n i hi) : Δ[0] ⟶ _) := by
  let s := (SSet.const (tailLast.{u} n i) : Δ[0] ⟶ _)
  let j := Subcomplex.homOfLE (tail_le.{u} n i hi)
  have h : s ≫ j = SSet.const (rightHornLastVertex n i hi) := SSet.const_comp _ _
  rw [← h]
  exact rightFibrations.llp.comp_mem _ _ (point_rightAnodyne n i) (tail_rightAnodyne n i hi)

/-- Evaluating a section of a right fibration over a specified horn at the last vertex
is a trivial Kan fibration onto the actual pullback fiber. The horn map need not extend. -/
public theorem rlp_monomorphisms_pointSectionEvaluation_rightHorn {X S : SSet.{u}} {p : X ⟶ S}
    (hp : rightFibrations p) (n : ℕ) (i : Fin (n + 2)) (hi : 0 < i) (b : (Λ[n + 1, i] : SSet.{u}) ⟶ S) :
    (monomorphisms SSet.{u}).rlp (pointSectionEvaluation p b (SSet.const (rightHornLastVertex n i hi))) :=
  rlp_monomorphisms_pointSectionEvaluation_of_rightAnodyne p hp b _ (rightAnodyneExtensions_rightHornLastVertex n i hi)

end
end LeanFormalizations.Quasicategories
