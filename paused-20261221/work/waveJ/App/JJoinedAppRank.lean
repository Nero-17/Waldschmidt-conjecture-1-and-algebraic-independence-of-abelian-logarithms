import JPack1431AppFrame
namespace Q484.Unnumbered
open Real Filter Asymptotics Q484.Spectral

theorem actualRankFrameContradiction {ι : Type*} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (C Z accelerated F : ∀ i, Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (frame : ∀ᶠ i in l, Z i = 1 + F i)
    (den : ∀ᶠ i in l, ∀ u v, ∃ a : ℤ, (2:ℝ)^(B i) * C i u v = a)
    (first : ∀ᶠ i in l, ∀ u v, ∃ a : ℤ, |Z i u v - accelerated i u v - C i u v -
      (2:ℝ)^(100*E i) * a| ≤ 1/(2:ℝ)^(100*E i))
    (second : ∀ᶠ i in l, ∀ u v, ∃ b : ℤ, |F i u v - accelerated i u v -
      (2:ℝ)^(20*E i) * b| ≤ 1/(2:ℝ)^(19*E i))
    (save : ∃ᶠ i in l, C i ≠ 0 →
      2 * (log ((C i).rank : ℝ) / log 2) ≤ 2 * (E i : ℝ) - δ * E i / 2) : False := by
  refine coherent_frequent_frame_contradiction h E B hh r hr he k K hb hd C Z accelerated F frame
    ?_ first second ?_
  · filter_upwards [den] with i h
    intro u v
    exact ⟨B i,le_rfl,h u v⟩
  · refine save.mono ?_
    intro i hi hn
    refine csSup_le ⟨_,rankSpectrumN6,rfl⟩ ?_
    rintro _ ⟨q,rfl⟩
    change 2 * (log (q.value (C i)) / log 2) ≤ _
    rw [realSpectrumRankN6]
    exact hi hn

end Q484.Unnumbered
