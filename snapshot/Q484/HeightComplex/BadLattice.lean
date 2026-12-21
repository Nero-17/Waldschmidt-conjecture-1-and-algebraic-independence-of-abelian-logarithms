import Mathlib

namespace Q484.Height

private theorem unique_period_digit {N : ℕ} [NeZero N] (a b : ZMod N)
    (k l : ℤ) {s p r : ℝ}
    (ha : |s + (a.val : ℝ)/N - (p + k)| < r)
    (hb : |s + (b.val : ℝ)/N - (p + l)| < r)
    (hr : 2*r*N ≤ 1) : a = b := by
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  let t : ℤ := (a.val : ℤ) - b.val - (k-l)*N
  have he : (t : ℝ) = ((s + (a.val : ℝ)/N - (p + k)) -
      (s + (b.val : ℝ)/N - (p + l))) * N := by
    dsimp [t]
    push_cast
    field_simp
    ring
  have ht : |(t : ℝ)| < 1 := by
    rw [he, abs_mul, abs_of_pos hn]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ hn) hr
    have h₁ := abs_lt.mp ha
    have h₂ := abs_lt.mp hb
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have ht' : |t| < 1 := by exact_mod_cast ht
  have hz : t = 0 := by
    obtain ⟨hlo,hhi⟩ := abs_lt.mp ht'
    omega
  have h := congrArg (fun x : ℤ => (x : ZMod N)) hz
  simp [t, sub_eq_zero] at h
  exact h

private theorem lattice_projection {N : ℕ} [NeZero N] (s p ω₁ ω₂ : ℂ)
    (u v : ℂ →L[ℝ] ℝ) (hu : u ω₁ = 1) (hu' : u ω₂ = 0)
    (hv : v ω₁ = 0) (hv' : v ω₂ = 1)
    {C ε : ℝ} (cu : ‖u‖ ≤ C) (cv : ‖v‖ ≤ C)
    (a : ZMod N × ZMod N) (k l : ℤ)
    (h : dist (s + ((a.1.val : ℝ)/N) • ω₁ + ((a.2.val : ℝ)/N) • ω₂)
      (p + (k : ℝ) • ω₁ + (l : ℝ) • ω₂) < 8*ε) :
    |u s + (a.1.val : ℝ)/N - (u p + k)| < 8*C*ε ∧
    |v s + (a.2.val : ℝ)/N - (v p + l)| < 8*C*ε := by
  have hc : 0 < C := by
    have hne : u ≠ 0 := by
      intro he
      rw [he] at hu
      simp at hu
    exact (norm_pos_iff.mpr hne).trans_le cu
  rw [dist_eq_norm] at h
  have proj (f : ℂ →L[ℝ] ℝ) (hf : ‖f‖ ≤ C) :
      |f (s + ((a.1.val : ℝ)/N) • ω₁ + ((a.2.val : ℝ)/N) • ω₂ -
        (p + (k : ℝ) • ω₁ + (l : ℝ) • ω₂))| < 8*C*ε := by
    rw [← Real.norm_eq_abs]
    refine lt_of_le_of_lt (f.le_opNorm _) ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hf (norm_nonneg _)) ?_
    exact (mul_lt_mul_of_pos_left h hc).trans_eq (by ring)
  constructor
  · simpa only [map_sub,map_add,map_smul,hu,hu',smul_eq_mul,mul_zero,mul_one,add_zero]
      using proj u cu
  · simpa only [map_sub,map_add,map_smul,hv,hv',smul_eq_mul,mul_zero,mul_one,add_zero]
      using proj v cv

/-- A disc on the quotient torus, including all lattice translates at once,
contains at most one pair of N-torsion digits. -/
theorem bad_lattice_disc {N : ℕ} [NeZero N] (s p ω₁ ω₂ : ℂ)
    (u v : ℂ →L[ℝ] ℝ) (hu : u ω₁ = 1) (hu' : u ω₂ = 0)
    (hv : v ω₁ = 0) (hv' : v ω₂ = 1)
    {C ε : ℝ} (cu : ‖u‖ ≤ C) (cv : ‖v‖ ≤ C) (hsmall : 16*C*ε*N ≤ 1) :
    ∃ t : Finset (ZMod N × ZMod N), t.card ≤ 1 ∧
      ∀ (a : ZMod N × ZMod N) (k l : ℤ),
        dist (s + ((a.1.val : ℝ)/N) • ω₁ + ((a.2.val : ℝ)/N) • ω₂)
          (p + (k : ℝ) • ω₁ + (l : ℝ) • ω₂) < 8*ε → a ∈ t := by
  classical
  let t := Finset.univ.filter fun a : ZMod N × ZMod N => ∃ k l : ℤ,
    dist (s + ((a.1.val : ℝ)/N) • ω₁ + ((a.2.val : ℝ)/N) • ω₂)
      (p + (k : ℝ) • ω₁ + (l : ℝ) • ω₂) < 8*ε
  refine ⟨t, Finset.card_le_one.mpr ?_, fun a k l h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, l, h⟩⟩
  intro a ha b hb
  obtain ⟨k,l,h⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨m,n,h'⟩ := (Finset.mem_filter.mp hb).2
  have pa := lattice_projection s p ω₁ ω₂ u v hu hu' hv hv' cu cv a k l h
  have pb := lattice_projection s p ω₁ ω₂ u v hu hu' hv hv' cu cv b m n h'
  have hr : 2*(8*C*ε)*N ≤ 1 := by linarith
  exact Prod.ext (unique_period_digit _ _ k m pa.1 pb.1 hr)
    (unique_period_digit _ _ l n pa.2 pb.2 hr)

theorem bad_lattice_loci {J P : Type} [Fintype J] [Fintype P] {N : ℕ} [NeZero N]
    (shift : J → ℂ) (pole : J → P → ℂ) (ω₁ ω₂ : ℂ)
    (u v : ℂ →L[ℝ] ℝ) (hu : u ω₁ = 1) (hu' : u ω₂ = 0)
    (hv : v ω₁ = 0) (hv' : v ω₂ = 1)
    {C ε δ : ℝ} (_hC : 0 ≤ C) (_hε : 0 ≤ ε) (cu : ‖u‖ ≤ C) (cv : ‖v‖ ≤ C)
    (hd : δ ≤ 1) (hsmall : 16*C*ε*N ≤ 1) (hN : Fintype.card P*Fintype.card J ≤ N) :
    ∃ loci : J → Finset (ZMod N × ZMod N),
      (∑ j, (loci j).card)*⌊(N : ℝ)^δ⌋₊ ≤ N^2 ∧
      ∀ j (a : ZMod N × ZMod N) p (k l : ℤ),
        dist (shift j + ((a.1.val : ℝ)/N) • ω₁ + ((a.2.val : ℝ)/N) • ω₂)
          (pole j p + (k : ℝ) • ω₁ + (l : ℝ) • ω₂) < 8*ε → a ∈ loci j := by
  classical
  choose t ht hm using fun j p => bad_lattice_disc (N := N) (shift j) (pole j p)
    ω₁ ω₂ u v hu hu' hv hv' cu cv hsmall
  let loci := fun j => Finset.univ.biUnion (t j)
  have hj (j : J) : (loci j).card ≤ Fintype.card P := by
    calc
      _ ≤ ∑ p : P, (t j p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : P, 1 := Finset.sum_le_sum fun p _ => ht j p
      _ = _ := by simp
  have hsum : (∑ j, (loci j).card) ≤ N := by
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
    exact hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from NeZero.pos N)
  have hpow : (N : ℝ)^δ ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hn hd).trans_eq (Real.rpow_one _)
  have hfloor : ⌊(N : ℝ)^δ⌋₊ ≤ N := by simpa using Nat.floor_mono hpow
  refine ⟨loci, ?_, ?_⟩
  · rw [pow_two]
    exact Nat.mul_le_mul hsum hfloor
  · intro j a p k l h
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hm j p a k l h⟩

end Q484.Height
