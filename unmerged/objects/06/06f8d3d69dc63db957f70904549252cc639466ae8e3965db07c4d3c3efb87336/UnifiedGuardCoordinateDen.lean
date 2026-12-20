import Q484.SignedDirection.UnifiedGuardCoordinatePrice
import Q484.Smooth.Principal
namespace Q484.HeightGrid
open Q484.Smooth NumberField
open scoped NumberField Classical
variable {K : Type} [NormedField K] [NumberField K]
theorem guardCoordinateDen (p d : ℕ) (x : ℕ → K) (s : ℕ) {N : ℕ} (hN : 0 < N)
    {a cut : ℕ} (hx : ∀ j ≤ cut, IdealClears (Ideal.span {(a:𝓞 K)}) (x j)) (j : ℕ) (hj : j ≤ cut) :
    IdealClears (Ideal.span {((a*N^cut*cut.factorial:ℕ) : 𝓞 K)})
      (guardCoordinateScalar p d x ((s:K)/N) j) := by
  obtain ⟨b,hb⟩ := hx j hj _ (Ideal.subset_span (Set.mem_singleton _))
  rw [map_natCast] at hb
  obtain ⟨m,hm⟩ := Nat.factorial_dvd_factorial hj
  have hn : (N:K) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hf : (j.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  apply idealClears_natCast
  have he : ((a*N^cut*cut.factorial:ℕ) : K) * guardCoordinateScalar p d x ((s:K)/N) j =
      ((N^(cut-j)*m*(p^3)^d*s^j:ℕ):K) * ((a:K)*x j) := by
    rw [guardCoordinateScalar,hm,div_pow]
    simp only [Nat.cast_mul,Nat.cast_pow]
    rw [show (N:K)^cut = (N:K)^(cut-j)*(N:K)^j by rw [← pow_add,Nat.sub_add_cancel hj]]
    field_simp [hn,hf] <;> ring
  rw [he,hb]
  have hnat (n : ℕ) : (n:K) ∈ (integralClosure ℤ K).toSubring := by simp
  exact (integralClosure ℤ K).toSubring.mul_mem (hnat _) (RingOfIntegers.isIntegral_coe b)
#print axioms guardCoordinateDen
end Q484.HeightGrid



