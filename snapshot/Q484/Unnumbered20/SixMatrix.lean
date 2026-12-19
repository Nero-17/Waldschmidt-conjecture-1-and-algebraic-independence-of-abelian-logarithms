import Q484.Unnumbered.AppBRankActual
import Q484.Perimeter.TwoRank

namespace Q484.Unnumbered
open Real Filter Topology Asymptotics Q484.Spectral Q484.Perimeter

/-- ATG §15, pp. 70–74, at the two frame terminals. The first estimate
is uniform in the program. The compressed output and controller identity
are required only at one program. The ordinary evaluation is taken at
distance two. Denominator exponents may depend on the entry. -/
theorem appB_controller_rank {ι : Type*} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (U : ι → Type*) (Z W : ∀ i, U i → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (first : ∀ᶠ i in l, ∀ u : U i, ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z i u - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      ∃ Q : OrdinarySystem Bool, C ≠ 0 →
        2 * (log (Q.value (fun _ => Fin (2^(E i)))
          (fun x => (C (x false) (x true) : ℂ))) / log 2) ≤
          2 * (E i : ℝ) - δ * E i / 2)
    (controller : ∃ᶠ i in l, ∃ u : U i, ∃ F : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z i u = 1 + F ∧ ∀ x y, ∃ a : ℤ,
        |F x y - W i u x y - (2:ℝ)^(20*E i) * a| ≤ 1/(2:ℝ)^(19*E i)) :
    False := by
  apply appB_rank_actual h E B hh r hr he k K hb hd
  apply (controller.and_eventually first).mono
  rintro i ⟨⟨u,F,hz,hF⟩,hall⟩
  obtain ⟨C,G,L,eq,hC,hG,hL,Q,save⟩ := hall u
  refine ⟨Z i u,W i u,F,C,G,L,hz,eq,?_,hG,hL,hF,?_⟩
  · intro x y
    obtain ⟨b,hb',a,ha⟩ := hC x y
    refine ⟨(2:ℤ)^(B i - b) * a, ?_⟩
    push_cast
    rw [← ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb']
  · intro pos
    have hn : C ≠ 0 := by
      intro hc
      simp [hc] at pos
    simpa only [twoSite_rank] using save hn

#print axioms appB_controller_rank
end Q484.Unnumbered
