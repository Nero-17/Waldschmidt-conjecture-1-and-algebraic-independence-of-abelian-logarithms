import Q484.MixedSlots.ThreeGridZeroOriginalRankN7
import Q484.MixedSlots.ThreeGridZeroOriginalNormN7

namespace Q484.Crystal.NeroFirstCopy
open Q484.Smooth Q484.Mixed Q484.Arch Q484.Local
open scoped Classical

theorem threeGridZeroPatchN7 {K G V Ω : Type} [Field K] [Fintype G] [DecidableEq G]
    {F : V → Type} [∀ v, NormedField (F v)] {d J : ℕ}
    (embed : ∀ v, K →+* F v)
    (left : Ω → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (sample : ∀ v, Ω → Matrix (JetIndex d J × G) (JetIndex d J × G) (F v))
    (bad : V → Finset G) {c : ℕ} (count : ∀ v, (bad v).card ≤ c)
    {H scale : ℝ}
    (hnorm : ∀ v u i j, ‖embed v (left u i j)‖ ≤ (2:ℝ)^H)
    (caps : ∀ v u (i : JetIndex d J × G), i.2 ∈ bad v → ∀ j, ‖sample v u i j‖ ≤ (2:ℝ)^H)
    (error : ∀ v u (i : JetIndex d J × G), i.2 ∉ bad v → ∀ j,
      ‖embed v (left u i j) - sample v u i j‖ ≤ (2:ℝ)^(-40 * scale)) :
    ∃ original : ∀ v, Ω → Matrix (JetIndex d J × G) (JetIndex d J × G) (F v),
      (∀ v u, ((left u).map (embed v) - original v u).rank ≤ Fintype.card (JetIndex d J) * c) ∧
      (∀ v u i j, ‖original v u i j‖ ≤ (2:ℝ)^H) ∧
      (∀ v u i j, ‖(original v u - sample v u) i j‖ ≤ (2:ℝ)^(-40 * scale)) := by
  let original : ∀ v, Ω → Matrix (JetIndex d J × G) (JetIndex d J × G) (F v) :=
    fun v u => Matrix.of fun i j =>
      if i.2 ∈ bad v then sample v u i j else embed v (left u i j)
  have keep (v : V) (u : Ω) (i : JetIndex d J × G) (hi : i.2 ∉ bad v) (j) :
      original v u i j = embed v (left u i j) := by
    simp only [original, Matrix.of_apply, if_neg hi]
  have drop (v : V) (u : Ω) (i : JetIndex d J × G) (hi : i.2 ∈ bad v) (j) :
      original v u i j = sample v u i j := by
    simp only [original, Matrix.of_apply, if_pos hi]
  exact ⟨original, threeGridZeroOriginalRowsN7 embed left original bad count
      (fun v u y hy a j => (keep v u (a,y) hy j).symm),
    threeGridZeroOriginalNormN7 embed left original sample (fun v _ i => i.2 ∈ bad v)
      keep drop hnorm caps,
    threeGridZeroOriginalErrorN7 embed left original sample (fun v _ i => i.2 ∈ bad v)
      keep drop error⟩

#print axioms threeGridZeroPatchN7
end Q484.Crystal.NeroFirstCopy
