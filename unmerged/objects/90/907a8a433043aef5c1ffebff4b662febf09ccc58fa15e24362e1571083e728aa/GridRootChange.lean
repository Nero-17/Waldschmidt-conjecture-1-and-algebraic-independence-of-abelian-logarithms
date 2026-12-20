import Q484.HeightFull.PointCoordinates
namespace Q484.Height.PointBiextension
variable {A C L : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
  {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
  (V : D.Coordinates ι u Λ η)

theorem gridRootChange {N : ℕ} [NeZero N] {b : A} (x : D.H b)
    {v v' : ℤ × ℤ} {w c : ℂ} (hb : ι b = u (N • w))
    (hx : ι (D.π b x) = u (Λ v / N)) (period : ∀ m, u (Λ m) = 0)
    (eq : ((v.1 : ZMod N), (v.2 : ZMod N)) = ((v'.1 : ZMod N), (v'.2 : ZMod N)))
    (h : V.value b x (Λ v / N) (N • w) = Complex.exp (-(η v * w)) * c) :
    V.value b x (Λ v' / N) (N • w) = Complex.exp (-(η v' * w)) * c := by
  have lift (a b : ℤ) (e : (a : ZMod N) = b) : ∃ m : ℤ, b - a = N * m := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,e,sub_self]
  obtain ⟨p,hp⟩ := lift _ _ (congrArg Prod.fst eq)
  obtain ⟨q,hq⟩ := lift _ _ (congrArg Prod.snd eq)
  let m := (p,q)
  have hm : v' = v + N • m := by
    ext
    · exact (sub_eq_iff_eq_add'.mp (by simpa [m,nsmul_eq_mul] using hp : v'.1 - v.1 = N • m.1))
    · exact (sub_eq_iff_eq_add'.mp (by simpa [m,nsmul_eq_mul] using hq : v'.2 - v.2 = N • m.2))
  have hz : Λ v' / N = Λ v / N + Λ m := by
    rw [hm,map_add,map_nsmul,add_div,nsmul_eq_mul,mul_div_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  have he := V.left b 0 m (N • w) hb
  change algebraMap L ℂ 1 = V.value b (D.j b 0) (Λ m) (N • w) * Complex.exp (η m * (N • w)) at he
  rw [map_one,map_zero] at he
  have h0 : V.value b 0 (Λ m) (N • w) = Complex.exp (-(η m * (N • w))) := by
    rw [Complex.exp_neg,← one_div,eq_div_iff (Complex.exp_ne_zero _)]
    exact he.symm
  have ht := V.first b x 0 (Λ v / N) (Λ m) (N • w) hb hx (by rw [map_zero,map_zero,period])
  rw [add_zero] at ht
  rw [hz,ht,h,h0,mul_right_comm,← Complex.exp_add,hm,map_add,map_nsmul,nsmul_eq_mul,nsmul_eq_mul]
  ring_nf

#print axioms gridRootChange
end Q484.Height.PointBiextension


