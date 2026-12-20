import Q484.HeightFull.HValuePeriodGroup
namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk
variable {K L I : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2000000
theorem torsion_b_bound (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (x b : I → K) (hx : ∀ i, ‖g (x i)‖ ≤ (p:ℝ)^2)
    (i : I) (n : ℕ) (h : ¬ p ∣ n+2) (a : ℕ → I) (ha : a 0 = i)
    (neg : b (a n) = -b i)
    (sq : ∀ k, k < n → (b (a k) + b i - b (a (k+1)))^2 =
      x (a k) + x i + x (a (k+1))) : ‖g (b i)‖ ≤ (p:ℝ) := by
  have step (k : ℕ) (hk : k ≤ n) :
      ‖((k:L)+1)*g (b i) - g (b (a k))‖ ≤ (p:ℝ) := by
    induction k with
    | zero => simp [ha]
    | succ k ih =>
      have hm := congrArg g (sq k hk)
      simp only [map_pow,map_sub,map_add] at hm
      have hb : ‖g (b (a k)) + g (b i) - g (b (a (k+1)))‖ ≤ (p:ℝ) := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [← norm_pow,hm]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
          ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx _) (hx _))) (hx _))
      rw [Nat.cast_succ,show ((k:L)+1+1)*g (b i) - g (b (a (k+1))) =
        ((k:L)+1)*g (b i) - g (b (a k)) + (g (b (a k)) + g (b i) - g (b (a (k+1)))) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih (by omega)) hb)
  have hu : ‖((n+2:ℕ):L)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L) (n+2), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr h)
  have hs := step n le_rfl
  rw [neg,map_neg,show ((n:L)+1)*g (b i) - -g (b i) = ((n+2:ℕ):L)*g (b i) by push_cast; ring,
    norm_mul,hu,one_mul] at hs
  exact hs

theorem receive_H_torsion_group (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (E : WeierstrassCurve L) (W T : PowerSeries L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (x y b : I → K) (q : L)
    (hx : ∀ i, ‖g (x i)‖ ≤ (p:ℝ)^2) (hy : ∀ i, ‖g (y i)‖ ≤ (p:ℝ)^2)
    (orbit : ∀ i, ∃ (n : ℕ) (a : ℕ → I), ¬ p ∣ n+2 ∧ a 0 = i ∧ b (a n) = -b i ∧
      ∀ k, k < n → (b (a k) + b i - b (a (k+1)))^2 = x (a k) + x i + x (a (k+1))) (hg₂ : g g₂ = E.c₄/12) (hg₃ : g g₃ = E.c₆/216)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
        (z t : I → ℂ) (hs : ∀ i, S (z i) ≠ 0)
    (fx : ∀ i, f (x i) = Λ.weierstrassP (z i))
    (fy : ∀ i, f (y i) = Λ.derivWeierstrassP (z i))
    (fb : ∀ i, f (b i) = t i - ζ (z i)) :
    let F' := longX W⁻¹ T E.b₂
    let V := fun i => hValue (initialH F' (g (x i)) (g (y i)) (g (b i)) (g g₂)) q
    let s := q * hValue (sSeries F') q
    let xq := hValue F' q / q^2
    let yq := (-2) * hValue (ySeries F') q / q^3
    (∀ i, ‖V i‖ = 1) ∧
    (∀ i j k, z k = z i + z j → t k = t i + t j →
      let m := g (b i) + g (b j) - g (b k) + (g (y k)-yq)/(2*(g (x k)-xq))
      g (x k) ≠ xq ∧ s ≠ 0 ∧ m ≠ 0 ∧ V k = V i * V j / (-s * m)) ∧
    (∀ i j, z j = -z i → t j = -t i →
      xq ≠ g (x i) ∧ s ≠ 0 ∧ V j = s^2 * (xq-g (x i)) / V i) := by
  have hb (i : I) : ‖g (b i)‖ ≤ (p:ℝ)^2 := by
    obtain ⟨n,a,h,ha,neg,sq⟩ := orbit i
    exact (torsion_b_bound p g x b hx i n h a ha neg sq).trans
      (le_self_pow₀ (by exact_mod_cast hp.out.one_le) (by decide))
  exact receive_H_period_group p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃ E W T h1 h2 h3 h4 h6
    hw hflow x y b q hx hy hb hg₂ hg₃ hq hn z t hs fx fy fb
#print axioms receive_H_torsion_group
end Q484.Height
