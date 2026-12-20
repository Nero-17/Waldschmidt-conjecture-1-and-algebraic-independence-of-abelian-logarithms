import Q484.JointCrystal.Entry75FormSum
import Q484.JointCrystal.Entry75ChordKaehler
namespace Q484.JointCrystal
open Q484.Crystal KaehlerDifferential
variable {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
set_option maxHeartbeats 1200000

theorem entry75ChordSum (x y : K) (f g : K →ₐ[k] K) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (A B : k) (hxy : y^2=x^3+algebraMap k K A*x+algebraMap k K B)
    (hy : y ≠ 0) (hne : f x ≠ x)
    (hw : g x = (((-(s:K)*y)-f y)/(x-f x))^2-f x-x)
    (hz : g y = -(f y)-(((-(s:K)*y)-f y)/(x-f x))*(g x-f x))
    (a b : k) :
    let ω := (2*y)⁻¹ • D k K x
    let η := a • ω + b • (x • ω)
    ∃ c, pdPull g η - (pdPull f η - s • η) = D k K c := by
  intro ω η
  have eq₁ := congrArg f hxy
  simp only [map_add, map_mul, map_pow, AlgHom.commutes] at eq₁
  have eq₂ : (-(s:K)*y)^2 = x^3+algebraMap k K A*x+algebraMap k K B := by
    rcases hs with rfl | rfl <;> simpa using hxy
  have hy' : -(s:K)*y ≠ 0 := by rcases hs with rfl | rfl <;> simp [hy]
  obtain ⟨dw, dl⟩ := entry75ChordKaehler k (algebraMap k K A) (algebraMap k K B)
    (by simp) (by simp) (f x) (f y) x (-(s:K)*y) eq₁ eq₂ hne
    ((map_ne_zero_iff f f.injective).mpr hy) hy'
  rw [← hw, ← hz] at dw
  rw [← hw] at dl
  have hf : pdPull f ω = (2*f y)⁻¹ • D k K (f x) := by
    simp only [ω, pdPull_smul, map_inv₀, map_mul, map_ofNat, pdPull_D]
  have hsign : (2 * (-(s:K)*y))⁻¹ • D k K x = (-s) • ω := by
    rcases hs with rfl | rfl <;> simp [ω]
  rw [← hf, hsign] at dw dl
  refine entry75FormSum x _ f g s ω ?_ dl a b
  have nz : 2 * g y ≠ 0 := mul_ne_zero (by norm_num) ((map_ne_zero_iff g g.injective).mpr hy)
  simp only [ω, pdPull_smul, map_inv₀, map_mul, map_ofNat, pdPull_D] at dw ⊢
  rw [dw, inv_smul_smul₀ nz]

#print axioms entry75ChordSum
end Q484.JointCrystal
