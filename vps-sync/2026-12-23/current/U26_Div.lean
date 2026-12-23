import U26_Short
import Q484.Unnumbered.MinorPower

namespace Q484.Tensor
open Q484.Stopping Q484.Unnumbered Filter Real

private theorem u26_kill {z H u t : ℤ} (hz : z ≠ 0)
    (eq : z*t = (H+1+z)*u)
    (bound : |(u : ℝ)| < |(z : ℝ)| / (Int.gcd z (H+1) : ℝ)) : u = 0 := by
  have dg := Int.gcd_dvd_left z (H+1)
  have nz : (Int.gcd z (H+1) : ℤ) ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at dg
    exact hz dg
  have gp : (0 : ℝ) < (Int.gcd z (H+1) : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < (Int.gcd z (H+1) : ℤ) by omega)
  have hd : z ∣ (Int.gcd z (H+1) : ℤ) * u := by
    refine ⟨Int.gcdA z (H+1)*u + Int.gcdB z (H+1)*(t-u), ?_⟩
    rw [Int.gcd_eq_gcd_ab]
    linear_combination -Int.gcdB z (H+1) * eq
  by_contra hu
  have le := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero nz hu)) ((abs_dvd_abs _ _).mpr hd)
  rw [abs_mul, abs_of_nonneg (show (0:ℤ) ≤ (Int.gcd z (H+1) : ℤ) by positivity)] at le
  have lr : |(z : ℝ)| ≤ (Int.gcd z (H+1) : ℝ) * |(u : ℝ)| := by exact_mod_cast le
  exact lr.not_gt (by rw [mul_comm]; exact (lt_div_iff₀ gp).mp bound)

theorem u26_div_zero {z H : ℤ} (hz : z ≠ 0) (u : Fin 5 → ℤ)
    (eq : z * u 0 = (H+1+z) * u 1)
    (eq' : z * (H*u 2 + u 3) = (H+1+z)*u 4)
    (h : ∀ j, |(u j : ℝ)| < |(z : ℝ)| / (Int.gcd z (H+1) : ℝ))
    (hH : |u 3| < |H|) : ∀ j, u j = 0 := by
  have h1 := u26_kill hz eq (h 1)
  have h4 := u26_kill hz eq' (h 4)
  rw [h1,mul_zero] at eq
  rw [h4,mul_zero] at eq'
  have h0 := (mul_eq_zero.mp eq).resolve_left hz
  have e := (mul_eq_zero.mp eq').resolve_left hz
  have h3 : u 3 = 0 := by
    by_contra hn
    have hd : H ∣ u 3 := ⟨-u 2, by linear_combination e⟩
    exact hH.not_ge (Int.le_of_dvd (abs_pos.mpr hn) ((abs_dvd_abs _ _).mpr hd))
  rw [h3,add_zero] at e
  have h2 := (mul_eq_zero.mp e).resolve_left
    (abs_pos.mp ((abs_nonneg _).trans_lt hH))
  intro j
  fin_cases j <;> assumption

theorem u26_div_scale {α : Type*} {l : Filter α} {m : α → ℝ}
    (hm : Tendsto m l atTop) :
    ∀ᶠ t in l, 40320 * m t ^ (7/8 : ℝ) ≤ m t ^ (9/10 : ℝ) ∧
      (⌊m t ^ (9/10 : ℝ)⌋₊ : ℤ) <
        |(2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1| := by
  filter_upwards [sepMinorPower hm, hm.eventually (eventually_gt_atTop 0),
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1/40 by norm_num)).comp hm).eventually
      (eventually_ge_atTop 40320)] with t h ht hb
  change 40320 ≤ m t ^ (1/40 : ℝ) at hb
  refine ⟨?_,h.2⟩
  calc
    _ ≤ m t ^ (1/40 : ℝ) * m t ^ (7/8 : ℝ) :=
      mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos ht _).le
    _ = _ := by rw [← Real.rpow_add ht]; norm_num

set_option maxHeartbeats 2400000 in
theorem u26_div {κ : Type} [Fintype κ] [DecidableEq κ]
    {N m n B : ℕ} [NeZero N] (b : ℂ)
    (e : Option κ ≃ Fin 3 × Fin 3) (he : e none = (0,0))
    (a : Fin (n+1) → Option κ → ℤ)
    (lin : LinearIndependent ℂ (fun i => integralForm ℂ (a i)))
    (S T : AddSubgroup (Fin 3 × Fin 3 → ZMod N)) [Fintype S]
    (hT : ∀ X, sepInSpan a X → (fun i => (X (e.symm i) : ZMod N)) ∈ T)
    (U : Matrix (Multiplicative (Fin 3 × Fin 3 → ZMod N)) (Multiplicative S × Fin m) ℂ)
    (hU : U * sampleJets (latticePair S)
      (latticeNode (fun i : Fin 3 × Fin 3 => sepZ (2*Real.pi*Complex.I) b i.1 i.2)) m = 1)
    (g : (Fin 3 × Fin 3 → ZMod N) ≃+ (Fin 3 × Fin 3 → ZMod N))
    (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (hi : 1 < (S.map g.toAddMonoidHom ⊔ T).index)
    (hb : B^(n+1) ≤ (S.map g.toAddMonoidHom ⊔ T).index) (hidx : S.index = m)
    (z H : ℤ) (hH : 0 < H+1) (hm : H+1 ≤ m)
    (ha : ∀ i j, (a i j).natAbs ≤ B)
    (s : Fin (n+1) → ℂ)
    (h : ∀ i, ‖(sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2 -
      ∑ j, s j * (a j i : ℂ)‖ ≤ 1 / 2^m)
    (q : ℚ) (hq : |4*Real.pi^2 - q| < 1 / (q.den : ℝ)^2)
    (hcost : (Fintype.card κ + 1 : ℝ) * (Nat.factorial 9 * (m:ℝ)) *
      ((m:ℝ)^1 / 2^m) < 1 / (2*(q.den : ℝ)))
    (hu : 2 * (↑|(1-z)*(H+1+z)| : ℝ) * (Nat.factorial 9 * (m:ℝ)) < q.den)
    (hz : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ -H-1)
    (hscale : 40320 * (m:ℝ) ^ (7/8 : ℝ) ≤ (m:ℝ) ^ (9/10 : ℝ))
    (hlarge : (⌊(m:ℝ) ^ (9/10 : ℝ)⌋₊ : ℤ) < |H|) :
    |(z : ℝ)| / (Int.gcd z (H+1) : ℝ) ≤ (m:ℝ) ^ (9/10 : ℝ) := by
  obtain ⟨F,_,bound,⟨j,hj⟩,eq,eq'⟩ :=
    u26_short b e he a lin S T hT U hU g M hg hi hb hidx z H hH hm ha s h q hq
      hcost hu hz hz1 hz2
  let u := fun t => F (sampleFive e t)
  have small (t : Fin 5) : |(u t : ℝ)| ≤ (m:ℝ) ^ (9/10 : ℝ) :=
    (bound (sampleFive e t) (fun i => symmetricFive_bound t (e i).1 (e i).2)).trans hscale
  have hnat : (u 3).natAbs ≤ ⌊(m:ℝ) ^ (9/10 : ℝ)⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact small 3
  have hfour : |u 3| < |H| := by
    apply lt_of_le_of_lt _ hlarge
    have hn := Int.ofNat_le.mpr hnat
    simpa using hn
  by_contra! hgt
  exact hj (u26_div_zero hz u eq eq' (fun t => (small t).trans_lt hgt) hfour j)

#print axioms u26_div
end Q484.Tensor
