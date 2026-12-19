import LeanFormalizations.Quasicategories.SkeletalInduction

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.SkeletalInductionTests

-- Unique lifts along q are compatible on a colimit diagram: uniqueness
-- supplies naturality of the chosen lifts, and the cocone descends them.
private abbrev detects {Y Z : SSet.{u}} (q : Y ⟶ Z) (A : SSet.{u}) : Prop :=
  Function.Bijective (fun a : A ⟶ Y ↦ a ≫ q)

private theorem detects_colimit {Y Z : SSet.{u}} (q : Y ⟶ Z) {J : Type*} [Category* J]
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) (h : ∀ j, detects q (F.obj j)) :
    detects q c.pt := by
  classical
  constructor
  · intro a b hab
    apply hc.hom_ext
    intro j
    apply (h j).1
    simpa only [Category.assoc] using congrArg (c.ι.app j ≫ ·) hab
  · intro b
    choose a ha using fun j ↦ (h j).2 (c.ι.app j ≫ b)
    have fac (j : J) : a j ≫ q = c.ι.app j ≫ b := ha j
    let s : Cocone F := { pt := Y, ι := {
      app := a
      naturality := by
        intro j k f
        change F.map f ≫ a k = a j ≫ 𝟙 Y
        rw [Category.comp_id]
        apply (h j).1
        simp only [Category.assoc, fac, c.w_assoc] } }
    refine ⟨hc.desc s, hc.hom_ext (fun j ↦ ?_)⟩
    change c.ι.app j ≫ hc.desc s ≫ q = c.ι.app j ≫ b
    rw [← Category.assoc, hc.fac]
    exact fac j

-- Testing postcomposition on the standard simplices detects isomorphisms.
-- The final inverse comes from the test on Z; its other triangle uses the test on Y.
example {Y Z : SSet.{u}} (q : Y ⟶ Z) (test : ∀ n : ℕ, detects q Δ[n]) : IsIso q := by
  have all (A : SSet.{u}) : detects q A := by
    apply skeletalInduction (detects q) _ _ test _ _ A
    · intro X X' e h
      constructor
      · intro a b eq
        apply (cancel_epi e.hom).1
        apply h.1
        simpa only [Category.assoc] using congrArg (e.hom ≫ ·) eq
      · intro b
        obtain ⟨a, ha⟩ := h.2 (e.hom ≫ b)
        change a ≫ q = e.hom ≫ b at ha
        exact ⟨e.inv ≫ a, by change (e.inv ≫ a) ≫ q = b; rw [Category.assoc, ha, e.inv_hom_id_assoc]⟩
    · intro I X h
      exact detects_colimit q (coproductIsCoproduct X) (fun j ↦ h j.as)
    · intro A B C D f g i j sq _ hA hB hC
      apply detects_colimit q sq.isColimit
      rintro (⟨⟩ | ⟨⟨⟩⟩)
      · exact hA
      · exact hB
      · exact hC
    · intro F _ h
      exact detects_colimit q (colimit.isColimit F) h
  obtain ⟨g, hg⟩ := (all Z).2 (𝟙 Z)
  change g ≫ q = 𝟙 Z at hg
  refine ⟨⟨g, (all Y).1 ?_, hg⟩⟩
  change (q ≫ g) ≫ q = (𝟙 Y) ≫ q
  simp [Category.assoc, hg]

private abbrev HasVertex (X : SSet.{u}) := Nonempty (X _⦋0⦌)

-- A nonempty coproduct of vertex-bearing sets has a vertex. The empty
-- coproduct does not, so the closure assumption cannot exclude empty families.
example {I : Type u} [Nonempty I] (X : I → SSet.{u}) (h : ∀ i, HasVertex (X i)) :
    HasVertex (∐ X) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (h i).map ((Sigma.ι X i).app (op ⦋0⦌))

example : ¬ HasVertex (∐ fun _ : PEmpty.{u + 1} ↦ (Δ[0] : SSet.{u})) := by
  rintro ⟨v⟩
  let E := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
  let f : (∐ fun _ : PEmpty.{u + 1} ↦ (Δ[0] : SSet.{u})) ⟶ E := Sigma.desc (fun i ↦ i.elim)
  exact (f.app (op ⦋0⦌) v).property

#print axioms skeletalInduction

end LeanFormalizations.Quasicategories.SkeletalInductionTests
