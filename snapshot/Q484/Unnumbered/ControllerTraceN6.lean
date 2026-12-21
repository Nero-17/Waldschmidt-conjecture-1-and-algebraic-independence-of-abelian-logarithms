import Q484.Unnumbered20.SixMatrix

namespace Q484.Unnumbered
open Real Filter Asymptotics

/-- ATG p.74. Distinct valid selector/descriptor pairs with the same pin
assignment remain distinct summands. The identity selector is none. -/
theorem controller_trace_rank {ι : Type*} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (U : ι → Type) (W : ∀ i, U i → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (V : ∀ i, U i → Type) [∀ i u, Fintype (V i u)]
    (Trace Pair : ∀ i u, V i u → Type)
    [∀ i u v, Fintype (Trace i u v)] [∀ i u v, Fintype (Pair i u v)]
    (output : ∀ i u, Option (V i u) → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (term : ∀ i u v, Pair i u v → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (first : ∀ᶠ i in l, ∀ u : U i, ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      (∑ s, output i u s) - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (0 < C.rank → 2 * (log (C.rank : ℝ) / log 2) ≤ 2 * (E i : ℝ) - δ * E i / 2))
    (second : ∀ᶠ i in l, ∀ u : U i, ∀ x y, ∃ a : ℤ,
      |(∑ v, ∑ q, term i u v q) x y - W i u x y - (2:ℝ)^(20*E i) * a| ≤
        1/(2:ℝ)^(19*E i))
    (self : ∃ᶠ i in l, ∃ u : U i, output i u none = 1 ∧
      ∀ v, ∃ e : Trace i u v ≃ Pair i u v,
        output i u (some v) = ∑ t, term i u v (e t)) :
    False := by
  apply appB_rank_actual h E B hh r hr he k K hb hd
  apply (self.and_eventually (first.and second)).mono
  rintro i ⟨⟨u,hone,htrace⟩,hfirst,hsecond⟩
  obtain ⟨C,G,L,heq,hC,hG,hL,save⟩ := hfirst u
  refine ⟨∑ s, output i u s,W i u,∑ v, ∑ q, term i u v q,C,G,L,
    ?_,heq,?_,hG,hL,hsecond u,save⟩
  · rw [Fintype.sum_option,hone]
    refine congrArg (1 + ·) (Finset.sum_congr rfl ?_)
    intro v _
    obtain ⟨e,het⟩ := htrace v
    exact het.trans (Equiv.sum_comp e (term i u v))
  · intro x y
    obtain ⟨b,hb',a,ha⟩ := hC x y
    refine ⟨(2:ℤ)^(B i - b) * a, ?_⟩
    push_cast
    rw [← ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb']

#print axioms controller_trace_rank
end Q484.Unnumbered
