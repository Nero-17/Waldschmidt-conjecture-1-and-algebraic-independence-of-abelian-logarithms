import Q484.HeightFull.ChosenSample
import Q484.HeightGrid.StageNear

namespace Q484.HeightGrid
open Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion Filter MvPolynomial

theorem chosenGridCount (ι : Type) [Fintype ι] [DecidableEq ι]
    (places : ℕ) {k L D : ℕ} (hk : 2 ≤ k) (hL : L ≤ k^D) :
    (places : ℝ) * Fintype.card (ι → Fin L) ≤
      (2:ℝ)^(Real.logb 2 (max 1 (places:ℝ)) +
        (Real.logb 2 (k:ℝ) * (D:ℝ)) * (Fintype.card ι:ℝ)) := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have hp : 0 < max 1 (places:ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [Real.rpow_add h2, Real.rpow_logb h2 (by norm_num) hp,
    Real.rpow_mul_natCast h2.le, Real.rpow_mul_natCast h2.le,
    Real.rpow_logb h2 (by norm_num) hk', Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact mul_le_mul (le_max_right ..)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hL : (L:ℝ) ≤ (k:ℝ)^D) _)
    (by positivity) hp.le

theorem chosenGridLength {k t n deg fixed u v w : ℕ} (hk : 2 ≤ k) (hf : fixed ≤ k)
    (ht : t ≤ k^u) (hn : n ≤ k^v) (hd : deg ≤ k^w) :
    n*deg+fixed ≤ k^(v+w+2) ∧ t*(n*deg+fixed)+1 ≤ k^(u+(v+w+2)+1) := by
  have hm := Nat.mul_le_mul hn hd
  rw [← pow_add] at hm
  have h₁ : n*deg ≤ k^(v+w+1) :=
    hm.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h₂ : fixed ≤ k^(v+w+1) := hf.trans (by
    simpa using Nat.pow_le_pow_right (show 1 ≤ k by omega) (show 1 ≤ v+w+1 by omega))
  have hb : n*deg+fixed ≤ k^(v+w+2) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (k^(v+w+1)) hk
    omega
  refine ⟨hb,?_⟩
  have prod := Nat.mul_le_mul ht hb
  rw [← pow_add] at prod
  rw [pow_succ]
  have := Nat.mul_le_mul_left (k^(u+(v+w+2))) hk
  have hp : 0 < k^(u+(v+w+2)) := pow_pos (by omega) _
  omega

theorem chosenGridStages {κ : Type} [Fintype κ] [DecidableEq κ]
    {seq scale q : ℕ → ℕ} {p k : ℕ} {base : κ} {h : κ → ℂ}
    {forms : ℕ → Set (κ → ℤ)} {pool : ℕ → Finset ℕ}
    (growth : Tendsto scale atTop atTop) (sample : ∀ᶠ l in atTop, seq l = sampledIndex (forms l) (pool l) (q l) ∧
      ConditionedAt base h (forms l) (pool l) p k (scale l) (q l))
    (cut : ℕ → ℕ) (fixed u v w : ℕ) :
    ∀ᶠ l in atTop, cut (u+(v+w+2)+1) ≤ scale l ∧ scale l ≤ seq l ∧ seq l ≤ 2*scale l ∧
      2 ≤ seq l ∧ ∀ t n deg : ℕ, t ≤ seq l ^ u → n ≤ seq l ^ v → deg ≤ seq l ^ w →
        n*deg+fixed ≤ seq l^(v+w+2) ∧ t*(n*deg+fixed)+1 ≤ seq l^(u+(v+w+2)+1) := by
  filter_upwards [sample, growth.eventually (eventually_ge_atTop (cut (u+(v+w+2)+1))),
    growth.eventually (eventually_ge_atTop 2), growth.eventually (eventually_ge_atTop fixed)]
    with l hs hc hg hf
  have lo : scale l ≤ seq l := hs.1.symm ▸ hs.2.2.2.2.1
  have hi : seq l ≤ 2*scale l := hs.1.symm ▸ hs.2.2.2.2.2.1
  exact ⟨hc,lo,hi,hg.trans lo,fun _ _ _ => chosenGridLength (hg.trans lo) (hf.trans lo)⟩

#print axioms chosenGridCount
#print axioms chosenGridLength
#print axioms chosenGridStages
end Q484.HeightGrid
