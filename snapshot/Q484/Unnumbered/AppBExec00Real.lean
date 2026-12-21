import Q484.Unnumbered.AppBRealJoinN6
import Q484.Unnumbered.AppBGrowth

namespace Q484.Unnumbered
open Q484.Perimeter Real Filter Topology Asymptotics Q484.Spectral

/-- Appendix B, last paragraph at the stated precision, for a real spectral
point on the two original sites. No plane or auxiliary machine is required. -/
theorem appBExec00Real {ι : Type*} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in l, ∀ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      1 = C + G + L →
      (∀ u v, ∃ a : ℤ, (2:ℝ)^(B i) * C u v = a) →
      (∀ u v, ∃ a : ℤ, G u v = (2:ℝ)^(4*E i) * a) →
      (∀ u v, |L u v| ≤ 1/(2:ℝ)^(4*E i)) →
      ∀ q : RealSpectrumN6, 2 * (E i : ℝ) - δ * E i <
        2 * (log (q.value C) / log 2) := by
  obtain ⟨growth, poly⟩ := appB_growth h E B hh r hr he k K hb
  filter_upwards [growth_dominates h E hh growth, hh.eventually (eventually_ge_atTop 1),
    hh.eventually (detLossSmall (k+1) hd), poly] with i hE hi loss hpoly
  intro C G L eq hC hG hL q
  have lower := (determinant_rank (E:=E i) rfl (hi.trans hE) C G L eq hC hG hL).2.2.2.2
  obtain ⟨A,V,W,R,hA,hW,hR⟩ := Q484.Rank.rankFactor C
  have lo := q.restrict W C R
  rw [hW,hR,q.unit] at lo
  have up := q.restrict A (1 : Matrix (Fin C.rank) (Fin C.rank) ℝ) V
  rw [Matrix.mul_one,hA,q.unit] at up
  rw [le_antisymm up lo]
  exact lt_of_lt_of_le (sub_lt_sub_left (loss (E i) (B i) hE hpoly) _) lower

#print axioms appBExec00Real
end Q484.Unnumbered
