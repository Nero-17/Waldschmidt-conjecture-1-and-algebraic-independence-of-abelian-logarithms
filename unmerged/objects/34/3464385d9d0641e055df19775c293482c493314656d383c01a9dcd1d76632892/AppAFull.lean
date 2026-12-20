import Q484.Unnumbered.AppASelect
import Q484.Unnumbered.AppARank
import Q484.Unnumbered.AllScaleJoin

namespace Q484.Tensor
open Q484.Stopping

structure SepFull (κ : Type) [Fintype κ] [DecidableEq κ] (m : ℝ) (z H : ℤ) (δ : ℝ) where
  n : ℕ
  B : ℕ
  dim : n ≤ 7
  price : (B : ℝ)^(n+1) ≤ m
  a : Fin (n+1) → Option κ → ℤ
  X : Fin 5 → Option κ → ℤ
  lin : LinearIndependent ℂ (fun i => integralForm ℂ (a i))
  outside : integralForm ℂ (Pi.single (none : Option κ) 1) ∉
    Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i)) ∨ ∃ t, integralForm ℂ (X t) ∉
    Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i))
  basis : ∀ i j, (a i j).natAbs ≤ B
  unit : ∀ i j, |X i j| ≤ 1
  s : Fin (n+1) → ℂ
  dist : ∀ i, ‖((((1-z)*(H+1+z)) • (Pi.single none 1 : Option κ → ℤ)) i : ℂ) *
    (2*Real.pi*Complex.I)^2 +
    (((z*(z-1)) • X 0 + ((1-z)*(H+1+z)) • X 1) i : ℂ)*(2*Real.pi*Complex.I) +
    (((z*(z-1)) • (H • X 2 + X 3) + ((1-z)*(H+1+z)) • X 4) i : ℂ) -
    ∑ j, s j * (a j i : ℂ)‖ ≤ δ

theorem SepFull.project {κ : Type} [Fintype κ] [DecidableEq κ] {m δ : ℝ} {z H : ℤ}
    (p : SepFull κ m z H δ) (q : ℚ)
    (hq : |4*Real.pi^2 - q| < 1 / (q.den : ℝ)^2) (hδ : 0 ≤ δ)
    (hcost : (Fintype.card κ + 1 : ℝ) * (Nat.factorial 9 * m) * δ < 1 / (2*(q.den : ℝ)))
    (hu : 2 * (↑|(1-z)*(H+1+z)| : ℝ) * (Nat.factorial 9 * m : ℝ) < q.den)
    (hz1 : z ≠ 1) (hz2 : z ≠ -H-1) : Nonempty (SepProjected κ m z H δ) := by
  let R := (p.n+1+1)*(p.n+1).factorial*p.B^(p.n+1)
  have hr : (R : ℝ) ≤ Nat.factorial 9 * m := by
    have h := p.dim
    have hfac : ((p.n+1+1).factorial : ℝ) ≤ Nat.factorial 9 := by
      exact_mod_cast Nat.factorial_le (show p.n+1+1 ≤ 9 by omega)
    unfold R
    rw [← Nat.factorial_succ,Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul hfac p.price (by positivity) (by positivity)
  have hcost' : Fintype.card (Option κ) * (R : ℝ) * δ < 1 / (2*(q.den : ℝ)) := by
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (by positivity)) hδ) hcost
  have hu' : 2 * (|(1-z)*(H+1+z)| * (R : ℤ)) < (q.den : ℤ) := by
    rw [← mul_assoc]
    exact_mod_cast (mul_le_mul_of_nonneg_left hr
      (show (0 : ℝ) ≤ 2 * (↑|(1-z)*(H+1+z)| : ℝ) by positivity)).trans_lt hu
  obtain ⟨hxx,hdep⟩ := sepRankDrop p.a p.lin p.B p.basis ((1-z)*(H+1+z))
    (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hz1)) (by omega))
    ((z*(z-1)) • p.X 0 + ((1-z)*(H+1+z)) • p.X 1)
    ((z*(z-1)) • (H • p.X 2 + p.X 3) + ((1-z)*(H+1+z)) • p.X 4)
    q hq R le_rfl δ hδ hcost' hu' p.s p.dist
  obtain ⟨k,hk,u,c,hi,he⟩ := sepSelectRows (fun i j => p.a i (some j)) hdep p.s
  obtain ⟨t,ht⟩ := p.outside.resolve_left (not_not.mpr hxx)
  refine ⟨⟨k,p.B,hk.trans p.dim,?_,fun i j => p.a (u i) (some j),
    fun i j => p.X i (some j),⟨t,sepOutside p.a _ ht hxx u hi⟩,
    fun i j => p.basis _ _,fun i j => p.unit _ _,c,?_⟩⟩
  · apply le_trans _ p.price
    by_cases hb : p.B = 0
    · simp [hb]
    exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb)
      (Nat.succ_le_succ hk)
  · intro j
    rw [he]
    simpa only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Pi.single_eq_of_ne (Option.some_ne_none _),
      mul_zero,Int.cast_zero,zero_mul,zero_add] using p.dist (some j)

end Q484.Tensor
