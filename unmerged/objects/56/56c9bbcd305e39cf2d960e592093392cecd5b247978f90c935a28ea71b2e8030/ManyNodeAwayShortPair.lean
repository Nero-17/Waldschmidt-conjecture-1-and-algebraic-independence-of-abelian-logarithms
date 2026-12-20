import Q484.JointCrystal.ManyNodeAwayShort
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull NumberField Q484.AddChange Real
open scoped Classical
set_option maxHeartbeats 3000000

theorem ManyNodeAwayModel.multiple {F B : Type} [Field F] [NumberField F] [AddCommGroup B]
    {M m N : ℕ} [NeZero N] (v : FinitePlace F) {X : B → ℝ}
    (h : ManyNodeAwayModel N X (exp (2 * log ((v ((M*N:ℕ):F))⁻¹))))
    (hm : 0 < m) (hd : M ∣ m) :
    ManyNodeAwayModel N X (exp (2 * log ((v ((m*N:ℕ):F))⁻¹))) := by
  intro base pt hi ht D
  obtain ⟨bad,hb,g⟩ := h base pt hi ht D
  refine ⟨bad,hb,?_⟩
  intro x hx w hw
  obtain ⟨hne,hx'⟩ := g x hx w hw
  refine ⟨hne,hx'.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num)))⟩
  obtain ⟨k,rfl⟩ := hd
  have hM : 0 < M := Nat.pos_of_ne_zero (by intro he; simp [he] at hm)
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro he; simp [he] at hm)
  have h1 := integerLog_nonneg k v
  have hn : v ((M*N:ℕ):F) ≠ 0 := (map_ne_zero v).mpr
    (Nat.cast_ne_zero.mpr (Nat.mul_pos hM (NeZero.pos N)).ne')
  have hk' : v (k:F) ≠ 0 := (map_ne_zero v).mpr (Nat.cast_ne_zero.mpr hk.ne')
  rw [show M*k*N = M*N*k by ring, Nat.cast_mul (M*N) k, map_mul, log_inv, log_inv,
    log_mul hn hk']
  rw [log_inv] at h1
  linarith

theorem manyNodeAwayShortPair {K : Type} [Field K] [NumberField K] (g₂ g₃ h₂ h₃ : K) :
    ∃ M : ℕ, 0 < M ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      [he : ((markedShort g₂ g₃).baseChange F).IsElliptic]
      [he' : ((markedShort h₂ h₃).baseChange F).IsElliptic]
      {A B : Type} [AddCommGroup A] [AddCommGroup B]
      (a : A →+ WeierstrassCurve.Affine.Point ((markedShort g₂ g₃).baseChange F))
      (b : B →+ WeierstrassCurve.Affine.Point ((markedShort h₂ h₃).baseChange F)),
      Function.Injective a → Function.Injective b →
      ∀ (m N : ℕ) [NeZero N], 0 < m → M ∣ m → ∀ v : FinitePlace F,
        ManyNodeAwayModel N (fun P => v (markedX (a P))) (exp (2 * log ((v ((m*N:ℕ):F))⁻¹))) ∧
        ManyNodeAwayModel N (fun P => v (markedX (b P))) (exp (2 * log ((v ((m*N:ℕ):F))⁻¹))) := by
  obtain ⟨r,hr,ar⟩ := manyNodeAwayShort g₂ g₃
  obtain ⟨s,hs,bs⟩ := manyNodeAwayShort h₂ h₃
  refine ⟨r*s,mul_pos hr hs,?_⟩
  intro F _ _ _ _ _ A B _ _ a b ha hb m N _ hm hd v
  exact ⟨ManyNodeAwayModel.multiple v (ar F A a ha N v) hm ((dvd_mul_right r s).trans hd),
    ManyNodeAwayModel.multiple v (bs F B b hb N v) hm ((dvd_mul_left s r).trans hd)⟩
#print axioms manyNodeAwayShortPair
end Q484.JointCrystal
