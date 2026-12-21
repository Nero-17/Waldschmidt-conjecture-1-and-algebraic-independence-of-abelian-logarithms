import Q484.MixedFull.CorrectedTorusFinite
import Q484.Local.ReceiveScale
import Q484.Mixed.DivisionDisk

namespace Q484.Mixed
open MvPolynomial NumberField IsDedekindDomain Q484.Local Q484.Division
open scoped Classical NumberField
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {F K I T : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F]
    [Fintype I] [Fintype T] {d J N : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F)))

theorem correctedTorusJet_receive (j cut : ℕ) (hn : ¬p ∣ N)
    (ζ : T → Fˣ) (hζ : ∀ i, (ζ i : F) ^ N = 1) (a : T → ℤ) (t : Fin d) (w : Fin d → ℤ)
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) (m : (I ⊕ T) →₀ ℕ) :
    ‖algebraMap F (receiveField F p place v)
      ((correctedTorusJet I j N ζ a t (markedWeight I a t (fun i => (w i : F))) cut k).coeff m)‖ ≤
      (p : ℝ) ^ (cut + J + J) := by
  let L := receiveField F p place v
  have hN : N ≠ 0 := by intro h; exact hn (h ▸ dvd_zero p)
  have hs : ‖(p : L)‖ < 1 := by
    rw [receive_norm_cast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hlarge : 1 < ‖(p : L)⁻¹‖ := by
    rw [norm_inv,receive_norm_cast,inv_inv]
    exact_mod_cast hp.out.one_lt
  letI : NontriviallyNormedField L :=
    { (inferInstance : NormedField L) with non_trivial := ⟨_,hlarge⟩ }
  have hu : ‖(N : L)‖ = 1 := norm_natCast_of_not_dvd (F := L) hp.out hs hn
  have hf (r : ℕ) : ‖(r.factorial : L)‖⁻¹ ≤ (p : ℝ)^r := by
    have hh : ‖(p : L)‖ ^ (p - 1) ≤ ‖(p : L)‖ := by
      simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg (p : L)) hs.le
        (show 1 ≤ p-1 from Nat.sub_pos_of_lt hp.out.one_lt)
    have h := factorial_norm_ge_pow hp.out hs (norm_nonneg _) hs.le hh r
    rw [receive_norm_cast,inv_pow] at h
    have hb : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (pow_pos hb r)) h
  have h := correctedTorusJet_finite (FinitePlace.mk (vPrime (NeZero.ne place) v))
    j cut hN ζ hζ a t w k hk m
  let z : F := (((N ^ cut * cut.factorial : ℕ) : F))⁻¹ * (J.factorial : F)⁻¹ * (J.factorial : F)⁻¹
  have hh : FinitePlace.mk (vPrime (NeZero.ne place) v)
      ((correctedTorusJet I j N ζ a t (markedWeight I a t (fun i => (w i : F))) cut k).coeff m) ≤
      FinitePlace.mk (vPrime (NeZero.ne place) v) z := by
    simpa only [z,map_mul,map_inv₀] using h
  rw [receive_scale F p place v z] at hh
  refine ((receive_scale_le F p place v _ _ (norm_nonneg _)).mp hh).trans ?_
  simp only [z,map_mul,map_inv₀,map_natCast,map_pow,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_inv,
    norm_pow,hu,one_pow,one_mul,pow_add]
  exact mul_le_mul (mul_le_mul (hf cut) (hf J) (by positivity) (by positivity)) (hf J)
    (by positivity) (by positivity)

end Q484.Mixed
