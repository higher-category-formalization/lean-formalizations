module

public import LeanFormalizations.InfinityCosmos.JointTetrahedronSpaces
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.KanPullbackCospans

/-!
# Joint tetrahedra over varying horns

In [A2 §§1, 3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md)
the two 013 faces must agree over the *same* parameter.
Here the specified horns and the common rim vary in equivalence cores.
We compare the total spaces over compatible maps of bases and targets.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe v

namespace LeanFormalizations.Quasicategories.JointTetrahedron.Relative

open PrescribedTriangle

noncomputable section

variable {T T' Q R Z : SSet.{v}}
    {b : T ⟶ extensionCore ∂Δ[2] Q} {b' : T' ⟶ extensionCore ∂Δ[2] R}
    (s t : Horn b) (s' t' : Horn b')

abbrev solutions := pullback (faceMap s) (faceMap t)
abbrev parameter := pullback.snd (extensionCoreRestriction (horn 3 2).ι Q) s.hornMap
abbrev left := pullback.fst (faceMap s) (faceMap t)
abbrev right := pullback.snd (faceMap s) (faceMap t)
abbrev base := right s t ≫ parameter t

@[reassoc] theorem faceMap_parameter :
    faceMap s ≫ pullback.snd (extensionCoreRestriction (boundary 2).ι Q) b = parameter s :=
  pullback.lift_snd _ _ _

theorem same_base : left s t ≫ parameter s = base s t := by
  rw [← faceMap_parameter, base, ← faceMap_parameter, left, right, pullback.condition_assoc]

theorem fibration_base [Q.Quasicategory] : Fibration (base s t) := by
  let := fibration_extensionCoreRestriction (horn 3 2).ι Q
  let := kanFibration_pullback_snd (extensionCoreRestriction (horn 3 2).ι Q) t.hornMap
  let := fibration_faceMap s
  let := kanFibration_pullback_snd (faceMap s) (faceMap t)
  unfold base right parameter
  infer_instance

theorem kan_solutions [Q.Quasicategory] [T.KanComplex] : (solutions s t).KanComplex := by
  let := fibration_base s t
  exact isFibrant_of_fibration (base s t)

theorem ext {x y : Z ⟶ solutions s t} (e : x ≫ base s t = y ≫ base s t)
    (a : x ≫ left s t ≫ wholeMap s = y ≫ left s t ≫ wholeMap s)
    (d : x ≫ right s t ≫ wholeMap t = y ≫ right s t ≫ wholeMap t) :
    x = y := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc]
    exact a
  · change (x ≫ left s t) ≫ parameter s = (y ≫ left s t) ≫ parameter s
    rw [Category.assoc, Category.assoc, same_base, e]
  · rw [Category.assoc, Category.assoc]
    exact d
  · rw [Category.assoc, Category.assoc]
    exact e

/-- Test diagrams need no fibrancy. The two tetrahedra over the given
parameter must have exactly their prescribed horns and equal 013 faces. -/
theorem solution_iff (k : Z ⟶ T) (u v : Z ⟶ extensionCore Δ[3] Q) :
    (∃ x : Z ⟶ solutions s t, x ≫ base s t = k ∧
      x ≫ left s t ≫ wholeMap s = u ∧ x ≫ right s t ≫ wholeMap t = v) ↔
    u ≫ extensionCoreRestriction (horn 3 2).ι Q = k ≫ s.hornMap ∧
    v ≫ extensionCoreRestriction (horn 3 2).ι Q = k ≫ t.hornMap ∧
    u ≫ extensionCoreRestriction (stdSimplex.δ (2 : Fin 4)) Q =
      v ≫ extensionCoreRestriction (stdSimplex.δ (2 : Fin 4)) Q := by
  constructor
  · rintro ⟨x, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, wholeMap, pullback.condition, ← same_base]
      simp only [parameter, Category.assoc]
    · rw [Category.assoc, Category.assoc, wholeMap, pullback.condition, base, parameter,
        Category.assoc, Category.assoc]
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        ← faceMap_baseFace, ← faceMap_baseFace, left, right, pullback.condition_assoc]
  · rintro ⟨hu, hv, e⟩
    let a := pullback.lift u k hu
    let d := pullback.lift v k hv
    have ha : a ≫ wholeMap s = u := pullback.lift_fst _ _ _
    have hd : d ≫ wholeMap t = v := pullback.lift_fst _ _ _
    have h : a ≫ faceMap s = d ≫ faceMap t := by
      apply pullback.hom_ext
      · change _ ≫ baseFace b = _ ≫ baseFace b
        rw [Category.assoc, Category.assoc, faceMap_baseFace, faceMap_baseFace,
          ← Category.assoc, ← Category.assoc, ha, hd, e]
      · rw [Category.assoc, Category.assoc, faceMap_parameter, faceMap_parameter]
        exact (pullback.lift_snd _ _ hu).trans (pullback.lift_snd _ _ hv).symm
    exact ⟨pullback.lift a d h, by rw [base, right, pullback.lift_snd_assoc]
                                   exact pullback.lift_snd _ _ _,
      by rw [left, pullback.lift_fst_assoc, ha], by rw [right, pullback.lift_snd_assoc, hd]⟩

/-- The existing space at fixed horns is the point-parameter construction. -/
theorem at_point {r : (∂Δ[2] : SSet) ⟶ Q} (u v : Side r) :
    solutions (constantHorn u) (constantHorn v) = joint u v := rfl

section Comparison

variable (k : T ⟶ T') (m : Q ⟶ R)
    (hs : s.hornMap ≫ extensionCorePostcomp _ m = k ≫ s'.hornMap)
    (ht : t.hornMap ≫ extensionCorePostcomp _ m = k ≫ t'.hornMap)

private def change {A B : SSet.{v}} (i : A ⟶ B)
    {a : T ⟶ extensionCore A Q} {a' : T' ⟶ extensionCore A R}
    (h : a ≫ extensionCorePostcomp A m = k ≫ a') :
    prescribedExtensions i a ⟶ prescribedExtensions i a' :=
  pullback.map _ _ _ _ (extensionCorePostcomp B m) k (extensionCorePostcomp A m)
    (extensionCoreRestriction_naturality i m) h

include hs in
private theorem rim_eq : b ≫ extensionCorePostcomp _ m = k ≫ b' := by
  rw [← s.onRim, ← s'.onRim, Category.assoc, extensionCoreRestriction_naturality,
    ← Category.assoc, hs, Category.assoc]

include hs in
private theorem change_face (e : b ≫ extensionCorePostcomp _ m = k ≫ b') :
    change k m (horn 3 2).ι hs ≫ faceMap s' = faceMap s ≫ change k m (boundary 2).ι e := by
  apply pullback.hom_ext
  · change _ ≫ baseFace b' = _ ≫ baseFace b'
    rw [Category.assoc, Category.assoc, faceMap_baseFace]
    simp only [change, pullback.map, baseFace, wholeMap,
      pullback.lift_fst, ← Category.assoc]
    exact (congrArg (· ≫ extensionCorePostcomp _ m) (faceMap_baseFace s)).symm
  · rw [Category.assoc, Category.assoc, faceMap_parameter]
    simp only [parameter, change, pullback.map, pullback.lift_snd, ← Category.assoc]
    exact (congrArg (· ≫ k) (faceMap_parameter s)).symm

/-- Apply the same target map to both tetrahedra over the given base map. -/
def compare (hs : s.hornMap ≫ extensionCorePostcomp _ m = k ≫ s'.hornMap)
    (ht : t.hornMap ≫ extensionCorePostcomp _ m = k ≫ t'.hornMap) :
    solutions s t ⟶ solutions s' t' :=
  let e := rim_eq s s' k m hs
  pullback.map _ _ _ _ (change k m (horn 3 2).ι hs) (change k m (horn 3 2).ι ht)
    (change k m (boundary 2).ι e)
    (change_face s s' k m hs e).symm (change_face t t' k m ht e).symm

include hs ht

theorem compare_base :
    compare s t s' t' k m hs ht ≫ base s' t' = base s t ≫ k := by
  simp only [compare, base, right, parameter, change, pullback.map,
    pullback.lift_snd_assoc, pullback.lift_snd, Category.assoc]

theorem compare_left :
    compare s t s' t' k m hs ht ≫ left s' t' ≫ wholeMap s' =
      left s t ≫ wholeMap s ≫ extensionCorePostcomp Δ[3] m := by
  simp only [compare, left, wholeMap, change, pullback.map, pullback.lift_fst_assoc,
    pullback.lift_fst, Category.assoc]

theorem compare_right :
    compare s t s' t' k m hs ht ≫ right s' t' ≫ wholeMap t' =
      right s t ≫ wholeMap t ≫ extensionCorePostcomp Δ[3] m := by
  simp only [compare, right, wholeMap, change, pullback.map, pullback.lift_snd_assoc,
    pullback.lift_fst, Category.assoc]

omit hs ht in
private theorem kan {A B : SSet.{v}} [T.KanComplex] [Q.Quasicategory]
    (i : A ⟶ B) [Mono i] (a : T ⟶ extensionCore A Q) :
    (prescribedExtensions i a).KanComplex := by
  let := fibration_extensionCoreRestriction i Q
  let := kanFibration_pullback_snd (extensionCoreRestriction i Q) a
  exact isFibrant_of_fibration (pullback.snd (extensionCoreRestriction i Q) a)

variable [T.KanComplex] [T'.KanComplex] [Q.Quasicategory] [R.Quasicategory]

omit hs ht in
private theorem change_inverse {A B : SSet.{v}} (i : A ⟶ B) [Mono i]
    {a : T ⟶ extensionCore A Q} {a' : T' ⟶ extensionCore A R}
    (h : a ≫ extensionCorePostcomp A m = k ≫ a')
    (hk : HasSimplicialHomotopyInverse k) (hm : categoricalEquivalences m) :
    HasSimplicialHomotopyInverse (change k m i h) := by
  let : (extensionCore A Q).KanComplex := kanComplex_equivalenceCore _
  let : (extensionCore B Q).KanComplex := kanComplex_equivalenceCore _
  let : (extensionCore A R).KanComplex := kanComplex_equivalenceCore _
  let : (extensionCore B R).KanComplex := kanComplex_equivalenceCore _
  let := fibration_extensionCoreRestriction i Q
  let := fibration_extensionCoreRestriction i R
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans k
    (extensionCorePostcomp B m) (extensionCorePostcomp A m) h.symm
    (extensionCoreRestriction_naturality i m).symm hk
    (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (hm.ihom_map B))
    (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (hm.ihom_map A))

/-- Compatible equivalences of parameters and targets induce an equivalence
of total spaces. No choices of tetrahedra or paths are required. -/
theorem compare_inverse (hk : HasSimplicialHomotopyInverse k) (hm : categoricalEquivalences m) :
    HasSimplicialHomotopyInverse (compare s t s' t' k m hs ht) := by
  let := kan (horn 3 2).ι s.hornMap
  let := kan (horn 3 2).ι t.hornMap
  let := kan (horn 3 2).ι s'.hornMap
  let := kan (horn 3 2).ι t'.hornMap
  let := kan (boundary 2).ι b
  let := kan (boundary 2).ι b'
  let := fibration_faceMap s
  let := fibration_faceMap s'
  have e := rim_eq s s' k m hs
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (change k m (horn 3 2).ι ht) (change k m (horn 3 2).ι hs)
    (change k m (boundary 2).ι e)
    (change_face t t' k m ht e) (change_face s s' k m hs e)
    (change_inverse k m _ ht hk hm) (change_inverse k m _ hs hk hm)
    (change_inverse k m _ e hk hm)

end Comparison

/-- Restricting the two horns along any parameter map computes a strict
pullback. For a point carrying ordinary horns this identifies the fiber
with the original joint space via `at_point`. -/
theorem base_change {c : T' ⟶ extensionCore ∂Δ[2] Q} (u v : Horn c) (k : T' ⟶ T)
    (hu : u.hornMap = k ≫ s.hornMap) (hv : v.hornMap = k ≫ t.hornMap) :
    ∃ a : solutions u v ⟶ solutions s t, IsPullback a (base u v) (base s t) k ∧
      a ≫ left s t ≫ wholeMap s = left u v ≫ wholeMap u ∧
      a ≫ right s t ≫ wholeMap t = right u v ≫ wholeMap v := by
  obtain ⟨l, r, j⟩ := (solution_iff u v (base u v)
    (left u v ≫ wholeMap u) (right u v ≫ wholeMap v)).mp
    ⟨𝟙 _, Category.id_comp _, Category.id_comp _, Category.id_comp _⟩
  replace l := l.trans ((congrArg (base u v ≫ ·) hu).trans (Category.assoc _ _ _).symm)
  replace r := r.trans ((congrArg (base u v ≫ ·) hv).trans (Category.assoc _ _ _).symm)
  obtain ⟨a, ha, al, ar⟩ := (solution_iff s t _ _ _).mpr ⟨l, r, j⟩
  refine ⟨a, IsPullback.mk' ha ?_ ?_, al, ar⟩
  · intro W x y e d
    refine ext u v d ?_ ?_
    · rw [← al, ← Category.assoc x a, ← Category.assoc y a, e]
    · rw [← ar, ← Category.assoc x a, ← Category.assoc y a, e]
  · intro W x y e
    obtain ⟨l', r', j'⟩ := (solution_iff s t _ _ _).mp ⟨x, rfl, rfl, rfl⟩
    rw [e, Category.assoc y, ← hu] at l'
    rw [e, Category.assoc y, ← hv] at r'
    obtain ⟨z, hz, zl, zr⟩ := (solution_iff u v _ _ _).mpr ⟨l', r', j'⟩
    refine ⟨z, ext s t ?_ ?_ ?_, hz⟩
    · rw [Category.assoc, ha, ← Category.assoc, hz, e]
    · rw [Category.assoc, al, zl]
    · rw [Category.assoc, ar, zr]

namespace Universal

variable (Q)

/-- The base of all compatible pairs, including variation of the common rim. -/
abbrev pairs := pullback (extensionCoreRestriction rimInHorn Q)
  (extensionCoreRestriction rimInHorn Q)
abbrev one := pullback.fst (extensionCoreRestriction rimInHorn Q)
  (extensionCoreRestriction rimInHorn Q)
abbrev two := pullback.snd (extensionCoreRestriction rimInHorn Q)
  (extensionCoreRestriction rimInHorn Q)
abbrev rimMap := one Q ≫ extensionCoreRestriction rimInHorn Q
abbrev firstHorn : Horn (rimMap Q) := ⟨one Q, rfl⟩
abbrev secondHorn : Horn (rimMap Q) := ⟨two Q, pullback.condition.symm⟩
abbrev total := solutions (firstHorn Q) (secondHorn Q)
abbrev forget := base (firstHorn Q) (secondHorn Q)

private theorem fib [Q.Quasicategory] : Fibration (extensionCoreRestriction rimInHorn Q) := by
  have : Mono (rimInHorn.{v} ≫ (horn 3 2).ι) := by rw [rimInHorn_ι]; infer_instance
  let := mono_of_mono rimInHorn.{v} (horn 3 2).ι
  exact fibration_extensionCoreRestriction _ _

theorem kan_pairs [Q.Quasicategory] : (pairs Q).KanComplex := by
  let : (extensionCore Λ[3, 2] Q).KanComplex := kanComplex_equivalenceCore _
  let := fib Q
  let := kanFibration_pullback_snd (extensionCoreRestriction rimInHorn Q)
    (extensionCoreRestriction rimInHorn Q)
  exact isFibrant_of_fibration (two Q)

variable {Q} (m : Q ⟶ R)

def pairMap : pairs Q ⟶ pairs R :=
  pullback.map _ _ _ _ (extensionCorePostcomp _ m) (extensionCorePostcomp _ m)
    (extensionCorePostcomp _ m) (extensionCoreRestriction_naturality rimInHorn m)
    (extensionCoreRestriction_naturality rimInHorn m)

theorem pairMap_one : one Q ≫ extensionCorePostcomp _ m = pairMap m ≫ one R :=
  (pullback.lift_fst _ _ _).symm
theorem pairMap_two : two Q ≫ extensionCorePostcomp _ m = pairMap m ≫ two R :=
  (pullback.lift_snd _ _ _).symm

abbrev totalMap : total Q ⟶ total R :=
  compare (firstHorn Q) (secondHorn Q) (firstHorn R) (secondHorn R) (pairMap m) m
    (pairMap_one m) (pairMap_two m)

theorem totalMap_forget : totalMap m ≫ forget R = forget Q ≫ pairMap m :=
  compare_base _ _ _ _ _ _ _ _

/-- Compare both the base and the total space for the universal projection. -/
theorem comparison [Q.Quasicategory] [R.Quasicategory] (hm : categoricalEquivalences m) :
    HasSimplicialHomotopyInverse (pairMap m) ∧ HasSimplicialHomotopyInverse (totalMap m) := by
  let := kan_pairs Q
  let := kan_pairs R
  suffices h : HasSimplicialHomotopyInverse (pairMap m) from
    ⟨h, compare_inverse _ _ _ _ _ _ _ _ h hm⟩
  let := fib Q
  let := fib R
  let : (extensionCore Λ[3, 2] Q).KanComplex := kanComplex_equivalenceCore _
  let : (extensionCore Λ[3, 2] R).KanComplex := kanComplex_equivalenceCore _
  let : (extensionCore ∂Δ[2] Q).KanComplex := kanComplex_equivalenceCore _
  let : (extensionCore ∂Δ[2] R).KanComplex := kanComplex_equivalenceCore _
  have e := hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
    (hm.ihom_map Λ[3, 2])
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans (extensionCorePostcomp _ m)
    (extensionCorePostcomp _ m) (extensionCorePostcomp _ m)
    (extensionCoreRestriction_naturality rimInHorn m).symm
    (extensionCoreRestriction_naturality rimInHorn m).symm e e
    (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
      (hm.ihom_map ∂Δ[2]))

def classify : T ⟶ pairs Q :=
  pullback.lift s.hornMap t.hornMap (s.onRim.trans t.onRim.symm)

theorem classify_one : classify s t ≫ one Q = s.hornMap := pullback.lift_fst _ _ _
theorem classify_two : classify s t ≫ two Q = t.hornMap := pullback.lift_snd _ _ _

/-- Every family is a base change of the universal one. -/
theorem classifies :
    ∃ a : solutions s t ⟶ total Q, IsPullback a (base s t) (forget Q) (classify s t) ∧
      a ≫ left (firstHorn Q) (secondHorn Q) ≫ wholeMap (firstHorn Q) =
        left s t ≫ wholeMap s ∧
      a ≫ right (firstHorn Q) (secondHorn Q) ≫ wholeMap (secondHorn Q) =
        right s t ≫ wholeMap t :=
  base_change _ _ _ _ _ (classify_one s t).symm (classify_two s t).symm

theorem fiber {r : (∂Δ[2] : SSet) ⟶ Q} (u v : Side r) :
    ∃ a : joint u v ⟶ total Q, IsPullback a (stdSimplex.isTerminalObj₀.from _)
      (forget Q) (classify (constantHorn u) (constantHorn v)) := by
  obtain ⟨a, h, _⟩ := classifies (constantHorn u) (constantHorn v)
  rw [stdSimplex.isTerminalObj₀.hom_ext (base (constantHorn u) (constantHorn v))
    (stdSimplex.isTerminalObj₀.from _)] at h
  exact ⟨a, h⟩

end Universal

end

end LeanFormalizations.Quasicategories.JointTetrahedron.Relative
