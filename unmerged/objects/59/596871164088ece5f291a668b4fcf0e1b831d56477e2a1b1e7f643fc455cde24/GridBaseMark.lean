import Q484.HeightFull.OrbitCoverCenter
import Q484.Height.RootTower

namespace Q484.Height.PointBiextension
variable {A C L : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
  [IsAlgClosed L] {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
  (V : D.Coordinates ι u Λ η)

theorem gridBaseMark (N : ℕ) [NeZero N] (b : A) (x : D.H b) (z w γ t : ℂ)
    (hb : ι b = u w) (hx : ι (D.π b x) = u (z / N))
    (base : V.value b (N • x) z w = Complex.exp (γ - t * w)) :
    ∃ y : D.H b, N • y = N • x ∧ D.π b y = D.π b x ∧
      V.value b y (z / N) w = Complex.exp (γ / N - t / N * w) := by
  have hn := NeZero.ne N
  have hc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h := first_power V N b x (z / N) w hb hx
  rw [nsmul_eq_mul,mul_div_cancel₀ _ hc,base] at h
  have nz : V.value b x (z / N) w ≠ 0 := by
    intro e
    rw [e,zero_pow hn] at h
    exact Complex.exp_ne_zero _ h
  have he : (Complex.exp (γ / N - t / N * w) / V.value b x (z / N) w) ^ N = 1 := by
    rw [div_pow,← Complex.exp_nat_mul,← h,show (N : ℂ) * (γ / N - t / N * w) = γ - t * w by
      field_simp
      <;> ring,div_self (Complex.exp_ne_zero _)]
  obtain ⟨k,_,hk⟩ := (Complex.isPrimitiveRoot_exp N hn).eq_pow_of_pow_eq_one he
  let m := Additive.ofMul (canonicalRoot L N hn ^ k)
  have hm : N • m = 0 := by
    change (canonicalRoot L N hn ^ k) ^ N = 1
    rw [← pow_mul,mul_comm,pow_mul,(canonicalRoot_primitive L N hn).pow_eq_one,one_pow]
  refine ⟨x + D.j b m,?_,?_,?_⟩
  · rw [smul_add,← map_nsmul,hm,map_zero,add_zero]
  · rw [map_add,(D.ker b _).mpr ⟨m,rfl⟩,add_zero]
  · rw [center_translate V x m hb hx]
    change _ * algebraMap L ℂ ((canonicalRoot L N hn ^ k : Lˣ) : L) = _
    rw [Units.val_pow_eq_pow_val,map_pow,canonicalRoot_spec,hk,mul_div_cancel₀ _ nz]

#print axioms gridBaseMark
end Q484.Height.PointBiextension
