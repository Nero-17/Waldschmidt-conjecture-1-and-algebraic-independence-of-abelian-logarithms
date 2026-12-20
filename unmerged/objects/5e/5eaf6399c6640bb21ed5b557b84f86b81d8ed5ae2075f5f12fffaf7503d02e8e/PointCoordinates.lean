import Q484.HeightFull.PointCover
namespace Q484.Height.PointBiextension
variable {A C L : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
  (D : PointBiextension A L) (ι : A →+ C) (u : ℂ →+ C) (Λ η : ℤ × ℤ →+ ℂ)

/-- The coordinate is used only above the indicated pair of covering
parameters. It is unrestricted on inputs outside that fibre. -/
structure Coordinates where
  value : ∀ b, D.H b → ℂ → ℂ → ℂ
  origin : ∀ b w, ι b = u w → value b 0 0 w = 1
  first : ∀ b x y z v w, ι b = u w → ι (D.π b x) = u z → ι (D.π b y) = u v →
    value b (x+y) (z+v) w = value b x z w * value b y v w
  second : ∀ (n : ℕ) b d h x z w, ι b = u w → ι (D.π b x) = u z →
    value d (D.power n b d h x) z (n • w) = value b x z w ^ n
  left : ∀ b m v w, ι b = u w →
    algebraMap L ℂ (m.toMul : L) = value b (D.j b m) (Λ v) w * Complex.exp (η v * w)
  right : ∀ x v z, ι (D.π 0 x) = u z →
    algebraMap L ℂ ((D.trivial x).toMul : L) = value 0 x z (Λ v) * Complex.exp (η v * z)

variable {D ι u Λ η} (V : D.Coordinates ι u Λ η)
include V
theorem first_power (n : ℕ) (b : A) (x : D.H b) (z w : ℂ)
    (hb : ι b = u w) (hx : ι (D.π b x) = u z) :
    V.value b (n • x) (n • z) w = V.value b x z w ^ n := by
  induction n with
  | zero => rw [zero_smul,zero_smul,pow_zero,V.origin b w hb]
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul,V.first _ _ _ _ _ _ hb (by rw [map_nsmul,map_nsmul,hx,map_nsmul]) hx,
      ih,pow_succ]

theorem cover_of_coordinates (N : ℕ) (hn : N ≠ 0) (t a : killedBy N A) (v w : ℤ × ℤ)
    (ht : ι t.val = u (Λ w / N)) (ha : ι a.val = u (Λ v / N)) :
    D.Cover N t a (Λ v) (Λ w) (η v) (η w) := by
  obtain ⟨x,hx⟩ := D.surj t.val a.val
  obtain ⟨m,hm⟩ := (D.ker t.val (N • x)).mp (by rw [map_nsmul,hx]; exact a.property)
  have hxa := (congrArg ι hx).trans ha
  have red (z : ℂ) : N • (z / N) = z := by
    rw [nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
  refine ⟨x,m,V.value t.val x (Λ v / N) (Λ w / N),hx,hm.symm,?_,?_⟩
  · have h := first_power V N _ _ _ _ ht hxa
    rw [red,← hm] at h
    rw [V.left _ _ v _ ht,h]
  · have h := V.second N _ 0 t.property _ _ _ ht hxa
    rw [red] at h
    exact (V.right (D.power N _ 0 t.property x) w _ ((congrArg ι (D.overBase N t.val 0 t.property x)).trans hxa)).trans
      (congrArg (· * Complex.exp (η w * (Λ v / N))) h)
end Q484.Height.PointBiextension

