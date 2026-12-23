import N50_Apply
import N50_Entropy

namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Real Finset Filter
open scoped Classical Topology

private theorem n50_remove_mesh (r : ℕ) (w B : ℝ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / (R:ℝ)^(r+2)) atTop (𝓝 0) ∧
        ∀ᶠ R : ℕ in atTop, (R:ℝ)^(r+2) * w ≤
          (R:ℝ)^(r+2) * (B + C * δ) + loss R) : w ≤ B := by
  obtain ⟨C, _, hC⟩ := h
  have fixed (δ : ℝ) (hd : 0 < δ) : w ≤ B + C * δ := by
    obtain ⟨loss, hlim, hbound⟩ := hC δ hd
    have ht := (tendsto_const_nhds (x := B + C * δ)).add hlim
    rw [add_zero] at ht
    apply ge_of_tendsto ht
    filter_upwards [hbound, eventually_gt_atTop (0 : ℕ)] with R hr hR
    have hpos : 0 < (R:ℝ)^(r+2) := pow_pos (Nat.cast_pos.mpr hR) _
    change w ≤ B + C * δ + loss R / (R:ℝ)^(r+2)
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [mul_add, mul_div_cancel₀ _ hpos.ne']
    exact hr
  have hc : Continuous (fun δ : ℝ => B + C * δ) := by fun_prop
  have h0 : w ≤ B + C * 0 := by
    apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with δ hd
    exact fixed δ hd
  simpa using h0

set_option maxHeartbeats 1800000 in
theorem n50_limit (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    {r : ℕ} [Nontrivial (Fin r)] {S J U : Type} [Fintype S] [Fintype J] [Fintype U]
    (e : S ≃ Fin r) (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nonempty)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ) (hq : 0 < q)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ))
    (p : Fin r → ℝ × ℝ) (hp : Function.Injective p)
    (j : Fin r ↪ U) (x : U → ℝ × ℝ) (hj : ∀ i, x (j i) = p i)
    {L M : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (hz : geodesicLogBound (p ∘ e) D (fun i => (Z i : ℂ)) M) :
    let Y := originalIndicator support A D read
    let ε := frob (Y-Z-G) / frob Y
    let w := ∑ a, Real.logb 2 (Fintype.card (A a)) * Q484.Tensor.δ ((p ∘ e) '' support a)
    let ρ := log (1+3*ε) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 →
      w ≤ M + ρ * (siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
        L * patternEntropy ρ := by
  intro Y ε w ρ hρ
  let α := siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)
  have fixed (l u : ℝ) (hl : log (1+3*ε) / log 2 < l)
      (hu : (b : ℝ) / (b + (q : ℝ)) < u) :
      w ≤ M + (l+u)*α + L*patternEntropy (min (l+u) (2/3)) :=
    n50_remove_mesh r w _ (n50_apply extension comparison boundary e support A ha hs
      D read Z G b q hq hZ hG p hp j x hj tree hM hz l u hl hu)
  obtain ⟨l,u,hlu,_,ht,_⟩ := n50_slack ε b q hρ
  have hc : Continuous (fun z : ℝ => M + z*α + L*patternEntropy (min z (2/3))) :=
    (continuous_const.add (continuous_id.mul continuous_const)).add
      (continuous_const.mul (n50_entropy_cont.comp (continuous_id.min continuous_const)))
  have hfinal : w ≤ M + ρ*α + L*patternEntropy (min ρ (2/3)) := by
    apply ge_of_tendsto ((hc.tendsto ρ).comp ht)
    exact Eventually.of_forall fun n => fixed (l n) (u n) (hlu n).1 (hlu n).2.1
  rw [min_eq_left hρ] at hfinal
  exact hfinal

#print axioms n50_limit
end Q484.Spectral
