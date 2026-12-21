import Q484.HeightComplex.BadPeriods

namespace Q484.Height
noncomputable section

private def periodDigit (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, ZMod.val_lt _⟩
  invFun y := (y.val : ZMod N)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext ((ZMod.val_natCast N y.val).trans (Nat.mod_eq_of_lt y.isLt))

/-- A single lift on the translated elliptic grid at mesh 1/N.
The shift is arbitrary and the count does not depend on it. -/
theorem bad_pair_disc {N : ℕ} [NeZero N] (shift p ω₁ ω₂ : ℂ)
    (u v : ℂ →L[ℝ] ℝ) (hu : u ω₁ = 1) (hu' : u ω₂ = 0)
    (hv : v ω₁ = 0) (hv' : v ω₂ = 1)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (cu : ‖u‖ ≤ C) (cv : ‖v‖ ≤ C)
    (hsmall : 16*C*ε*N ≤ 1) :
    ∃ s : Finset (ZMod N × ZMod N), s.card ≤ 4 ∧
      ∀ a : ZMod N × ZMod N, dist (shift + ((a.1.val : ℝ)/N) • ω₁ +
        ((a.2.val : ℝ)/N) • ω₂) p ≤ 8*ε → a ∈ s := by
  let e : (ZMod N × ZMod N) ≃ Unit × (Fin N × Fin N) :=
    ((periodDigit N).prodCongr (periodDigit N)).trans (Equiv.punitProd _).symm
  obtain ⟨s,hs,hmem⟩ := bad_period_disc (NeZero.pos N) e (fun _ => shift) ω₁ ω₂ p
    u v hu hu' hv hv' hC hε cu cv
  refine ⟨s, ?_, hmem⟩
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have ha : (16*C*ε + (N : ℝ)⁻¹) * N ≤ 2 := by
    rw [add_mul,inv_mul_cancel₀ hn]
    linarith
  have ht : (s.card : ℝ) ≤ 4 := by
    calc
      _ ≤ _ := hs
      _ = ((16*C*ε + (N : ℝ)⁻¹)*N)^2 := by
        rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
        ring
      _ ≤ (2 : ℝ)^2 := pow_le_pow_left₀ (by positivity) ha 2
      _ = 4 := by norm_num
  exact_mod_cast ht

/-- The index P runs through lifts of the deleted points in the bounded
period box. The width is of order 1/N, independent of the interpolation
tube. Each starting row and each embedding can use its own shift. -/
theorem bad_pair_loci {J P : Type} [Fintype J] [Fintype P] {N : ℕ} [NeZero N]
    (shift : J → ℂ) (pole : J → P → ℂ) (ω₁ ω₂ : ℂ)
    (u v : ℂ →L[ℝ] ℝ) (hu : u ω₁ = 1) (hu' : u ω₂ = 0)
    (hv : v ω₁ = 0) (hv' : v ω₂ = 1)
    {C ε δ : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (cu : ‖u‖ ≤ C) (cv : ‖v‖ ≤ C)
    (hd : δ ≤ 1) (hsmall : 16*C*ε*N ≤ 1) (hN : 4*Fintype.card P*Fintype.card J ≤ N) :
    ∃ loci : J → Finset (ZMod N × ZMod N),
      (∑ j, (loci j).card)*⌊(N : ℝ)^δ⌋₊ ≤ N^2 ∧
      ∀ j (a : ZMod N × ZMod N) p, dist (shift j + ((a.1.val : ℝ)/N) • ω₁ +
        ((a.2.val : ℝ)/N) • ω₂) (pole j p) ≤ 8*ε → a ∈ loci j := by
  classical
  choose t ht hm using fun j p => bad_pair_disc (N := N) (shift j) (pole j p)
    ω₁ ω₂ u v hu hu' hv hv' hC hε cu cv hsmall
  let loci := fun j => Finset.univ.biUnion (t j)
  have hj (j : J) : (loci j).card ≤ 4 * Fintype.card P := by
    calc
      _ ≤ ∑ p : P, (t j p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : P, 4 := Finset.sum_le_sum fun p _ => ht j p
      _ = _ := by simp [Nat.mul_comm]
  have hsum : (∑ j, (loci j).card) ≤ N := by
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
    exact hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from NeZero.pos N)
  have hpow : (N : ℝ)^δ ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hn hd).trans_eq (Real.rpow_one _)
  have hfloor : ⌊(N : ℝ)^δ⌋₊ ≤ N := by
    simpa using Nat.floor_mono hpow
  refine ⟨loci, ?_, ?_⟩
  · rw [pow_two]
    exact Nat.mul_le_mul hsum hfloor
  · intro j a p h
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hm j p a h⟩

end
end Q484.Height
