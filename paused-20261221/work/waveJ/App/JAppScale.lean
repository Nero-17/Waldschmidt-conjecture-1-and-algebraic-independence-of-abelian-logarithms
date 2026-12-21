import Q484.Appendix25.ScalePass

namespace Q484.Unnumbered20
open Q484.Tensor Filter Real
open scoped Classical

theorem fwWitnessOfIndexNinth {κ : Type} [Fintype κ] [DecidableEq κ]
    {m : ℕ} {z : ℤ}
    (p : SmallNode κ m z
      ((2 : ℤ)^⌊(19/20 : ℝ) * (log m / log 2)⌋₊ - 1))
    (h : p.B ^ 9 < (p.S.map p.g.toAddMonoidHom ⊔ p.T).index) :
    Nonempty (FWSideTest κ m z
      ((2 : ℤ)^⌊(19/20 : ℝ) * (log m / log 2)⌋₊ - 1)) := by
  let D : ℝ := ((p.S.map p.g.toAddMonoidHom ⊔ p.T).index : ℝ)
  have hb : 1 ≤ (p.B : ℝ) := by exact_mod_cast p.pos
  have hpow : (p.B : ℝ) ^ 9 < D := by
    unfold D
    exact_mod_cast h
  have hd : 1 < D := lt_of_le_of_lt (one_le_pow₀ hb) hpow
  have hs : (p.B : ℝ) ≤ D ^ ((1 : ℝ) / 9) := by
    have hp := zero_lt_one.trans_le hb
    have hlog := Real.log_le_log (pow_pos hp 9) hpow.le
    rw [Real.log_pow] at hlog
    apply (Real.log_le_log_iff hp (Real.rpow_pos_of_pos (zero_lt_one.trans hd) _)).mp
    rw [Real.log_rpow (zero_lt_one.trans hd)]
    norm_num at hlog
    linarith
  let q : FWSideTest κ m z
      ((2 : ℤ)^⌊(19/20 : ℝ) * (log m / log 2)⌋₊ - 1) :=
    ⟨p.e,p.he,p.N,p.hn,p.S,p.hm,p.h,p.hs,p.enumS,p.hc,p.g,p.M,p.hg,p.n,p.B,
      p.a,p.lin,p.basis,p.T,p.hT,D,hd,le_rfl,hs,p.s,p.dist⟩
  exact ⟨q⟩

theorem fwPassOfIndexNinth {κ : Type} [Fintype κ] [DecidableEq κ]
    {m : ℕ} {z : ℤ}
    (p : SmallNode κ m z
      ((2 : ℤ)^⌊(19/20 : ℝ) * (log m / log 2)⌋₊ - 1))
    (h : p.B ^ 9 < (p.S.map p.g.toAddMonoidHom ⊔ p.T).index) :
    appASamplePass κ m z :=
  Or.inr (Or.inr (Or.inl (fwWitnessOfIndexNinth p h)))

#print axioms fwPassOfIndexNinth
end Q484.Unnumbered20
