import Q484.JointCrystal.PairRightMaskN6

namespace Q484.JointCrystal
open scoped Classical

theorem pairRightPermutationN6 {G V W B : Type} [AddGroup G] [Fintype G] [DecidableEq G]
    (bad : V → B → Finset G) (miss : Finset G)
    (accept : V × W → G → Prop) (perm : V × W → Equiv.Perm G)
    (source : V → Option B → W)
    (failed : ∀ v (b : Option B) y, y ∈ (match b with | none => miss | some i => bad v i) →
      ¬ accept (v,source v b) (perm (v,source v b) y))
    (relative : ∀ v b w z, ¬ accept (v,source v b) z →
      ¬ accept (v,w) (perm (v,w) ((perm (v,source v b)).symm z))) :
    ∀ v w y, y ∈ miss ∨ (∃ b, y ∈ bad v b) → ¬ accept (v,w) (perm (v,w) y) := by
  intro v w y hy
  have move (b : Option B) (h : y ∈ (match b with | none => miss | some i => bad v i)) :
      ¬ accept (v,w) (perm (v,w) y) := by
    simpa only [Equiv.symm_apply_apply] using relative v b w _ (failed v b y h)
  rcases hy with h | ⟨b,h⟩
  · exact move none h
  · exact move (some b) h

theorem pairRightTranslationN6 {G V W B : Type} [AddGroup G] [Fintype G] [DecidableEq G]
    (bad : V → B → Finset G) (miss : Finset G)
    (accept : V × W → G → Prop) (perm : V × W → Equiv.Perm G)
    (offset : V × W → G) (act : ∀ a y, perm a y = y + offset a)
    (source : V → Option B → W)
    (failed : ∀ v (b : Option B) y, y ∈ (match b with | none => miss | some i => bad v i) →
      ¬ accept (v,source v b) (y + offset (v,source v b)))
    (relative : ∀ v b w z, ¬ accept (v,source v b) z →
      ¬ accept (v,w) (z - offset (v,source v b) + offset (v,w))) :
    ∀ v w y, y ∈ miss ∨ (∃ b, y ∈ bad v b) → ¬ accept (v,w) (perm (v,w) y) := by
  apply pairRightPermutationN6 bad miss accept perm source
  · intro v b y hy
    rw [act]
    exact failed v b y hy
  · intro v b w z hz
    have inverse : (perm (v,source v b)).symm z = z - offset (v,source v b) := by
      apply (perm (v,source v b)).injective
      rw [Equiv.apply_symm_apply, act, sub_add_cancel]
    rw [inverse, act]
    exact relative v b w z hz

#print axioms pairRightPermutationN6
#print axioms pairRightTranslationN6
end Q484.JointCrystal

