import Q484.HeightFull.OrbitCoverCenter
import Q484.Height.RootTower

namespace Q484.Height.PointBiextension
variable {A C L : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
  {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
  (V : D.Coordinates ι u Λ η)

theorem gridBaseMarkRoot (N : ℕ) [NeZero N] (r : Lˣ) (hr : IsPrimitiveRoot (r : L) N) (b : A) (x : D.H b) (z w γ t : ℂ)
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
      field_simp,div_self (Complex.exp_ne_zero _)]
  obtain ⟨k,_,hk⟩ := (hr.map_of_injective (algebraMap L ℂ).injective).eq_pow_of_pow_eq_one he
  have hu : r ^ N = 1 := Units.ext (by simpa using hr.pow_eq_one)
  let m := Additive.ofMul (r ^ k)
  have hm : N • m = 0 := by
    change (r ^ k) ^ N = 1
    rw [← pow_mul,mul_comm,pow_mul,hu,one_pow]
  refine ⟨x + D.j b m,?_,?_,?_⟩
  · rw [smul_add,← map_nsmul,hm,map_zero,add_zero]
  · rw [map_add,(D.ker b _).mpr ⟨m,rfl⟩,add_zero]
  · rw [center_translate V x m hb hx]
    change _ * algebraMap L ℂ ((r ^ k : Lˣ) : L) = _
    rw [Units.val_pow_eq_pow_val,map_pow,hk,mul_div_cancel₀ _ nz]

theorem gridRootAdjust (N : ℕ) [NeZero N] (r : Lˣ) (hr : IsPrimitiveRoot (r : L) N)
    (b : A) (x : D.H b) (v : ℤ × ℤ) (w : ℂ)
    (hb : ι b = u (N • w)) (hx : ι (D.π b x) = u (Λ v / N)) (tors : N • x = 0) :
    ∃ y : D.H b, N • y = 0 ∧ D.π b y = D.π b x ∧
      V.value b y (Λ v / N) (N • w) = Complex.exp (-(η v * w)) := by
  have h := V.left b 0 v (N • w) hb
  rw [map_zero (D.j b),show ((0 : Additive Lˣ).toMul : L) = 1 from rfl,map_one] at h
  have base : V.value b (N • x) (Λ v) (N • w) = Complex.exp (0 - η v * (N • w)) := by
    rw [tors,zero_sub,Complex.exp_neg]
    exact eq_inv_of_mul_eq_one_left h.symm
  obtain ⟨y,hy,hp,he⟩ := gridBaseMarkRoot V N r hr b x (Λ v) (N • w) 0 (η v) hb hx base
  refine ⟨y,hy.trans tors,hp,?_⟩
  rw [he,zero_div,zero_sub,nsmul_eq_mul,← mul_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

#print axioms gridRootAdjust
end Q484.Height.PointBiextension

