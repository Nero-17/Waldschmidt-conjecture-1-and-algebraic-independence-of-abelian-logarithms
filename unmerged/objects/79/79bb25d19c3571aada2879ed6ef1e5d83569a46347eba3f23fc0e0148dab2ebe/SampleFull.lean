import Q484.Unnumbered.Expansion
import Q484.Unnumbered.AppAFull
namespace Q484.Tensor
open Q484.Stopping

def sampleFive {κ : Type} (e : Option κ ≃ Fin 3 × Fin 3) (t : Fin 5) (i : Option κ) :=
  symmetricFive t (e i).1 (e i).2

theorem sample_full {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : Option κ ≃ Fin 3 × Fin 3) (he : e none = (0,0))
    (m : ℕ) (z H : ℤ) (hH : 0 < H+1) (hm : H+1 ≤ m)
    (n B : ℕ) (hd : n ≤ 7) (hb : (B : ℝ)^(n+1) ≤ m)
    (a : Fin (n+1) → Option κ → ℤ)
    (hi : LinearIndependent ℂ (fun i => integralForm ℂ (a i)))
    (ho : integralForm ℂ (Pi.single (none : Option κ) 1) ∉
      Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i)) ∨
      ∃ t, integralForm ℂ (sampleFive e t) ∉
      Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i)))
    (ha : ∀ i j, (a i j).natAbs ≤ B)
    (s : Fin (n+1) → ℂ)
    (h : ∀ i, ‖(sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2 -
      ∑ j, s j * (a j i : ℂ)‖ ≤ 1 / 2^m) :
    Nonempty (SepFull κ m z H ((m:ℝ)^1 / 2^m)) := by
  have hpos : 0 < (H:ℝ)+1 := by exact_mod_cast hH
  have hp : (1:ℂ)+H ≠ 0 := by
    rw [add_comm]
    exact_mod_cast hH.ne'
  refine ⟨⟨n,B,hd,hb,a,sampleFive e,hi,ho,ha,
    fun t i => symmetricFive_bound t _ _,fun j => (1+(H:ℂ))*s j,?_⟩⟩
  intro i
  have hx : (Pi.single none 1 : Option κ → ℤ) i = symmetricEntry 0 0 (e i).1 (e i).2 := by
    have hiff : i = none ↔ (e i).1 = 0 ∧ (e i).2 = 0 := by
      rw [← e.injective.eq_iff,he,Prod.ext_iff]
    simp [Pi.single_apply,symmetricEntry,hiff]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hx, sampleFive, ← mul_assoc]
  have hu := sample_expansion (2*Real.pi*Complex.I) z H hp (e i).1 (e i).2
  simp only [← mul_assoc] at hu
  rw [← hu]
  have hs : (∑ j, (1+(H:ℂ)) * s j * (a j i : ℂ)) = (1+(H:ℂ)) * ∑ j, s j * (a j i : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
  rw [hs, ← mul_sub, norm_mul]
  have hn : ‖(1:ℂ)+H‖ ≤ (m:ℝ) := by
    rw [add_comm, ← Complex.ofReal_intCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact_mod_cast hm
  refine (mul_le_mul hn (h i) (norm_nonneg _) (Nat.cast_nonneg m)).trans_eq ?_
  rw [← mul_div_assoc, mul_one, pow_one]
#print axioms sample_full
end Q484.Tensor

