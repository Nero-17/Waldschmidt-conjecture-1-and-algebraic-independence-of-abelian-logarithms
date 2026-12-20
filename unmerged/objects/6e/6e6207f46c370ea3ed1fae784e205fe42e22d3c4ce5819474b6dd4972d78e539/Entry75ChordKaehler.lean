import Q484.JointCrystal.Entry75ChordDifferential
namespace Q484.JointCrystal
open KaehlerDifferential

private theorem chordSep {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {x y : M} (h : ∀ f : M →ₗ[K] K, f x = f y) : x = y := by
  by_contra hne
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (sub_ne_zero.mpr hne)
  rw [map_sub, h f, sub_self] at hf
  exact zero_ne_one hf

theorem entry75ChordKaehler (k : Type*) {K : Type*} [Field k] [Field K] [CharZero K]
    [Algebra k K] (A B : K) (hA : D k K A = 0) (hB : D k K B = 0)
    (x y u v : K) (hxy : y^2=x^3+A*x+B) (huv : v^2=u^3+A*u+B) (hxu : x ≠ u)
    (hy : y ≠ 0) (hv : v ≠ 0) :
    let l := (v-y)/(u-x)
    let w := l^2-x-u
    let z := -y-l*(w-x)
    D k K w = (2*z) • ((2*y)⁻¹ • D k K x + (2*v)⁻¹ • D k K u) ∧
    D k K l = (x-w) • ((2*y)⁻¹ • D k K x) + (u-w) • ((2*v)⁻¹ • D k K u) := by
  intro l w z
  have h (f : KaehlerDifferential k K →ₗ[K] K) := entry75ChordDifferential (f.compDer (D k K)) A B
    (show f (D k K A) = 0 by rw [hA,map_zero])
    (show f (D k K B) = 0 by rw [hB,map_zero]) x y u v hxy huv hxu hy hv
  constructor
  · apply chordSep (K:=K)
    intro f
    rw [map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_comm (2*y)⁻¹, mul_comm (2*v)⁻¹, ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact (h f).1
  · apply chordSep (K:=K)
    intro f
    simp only [map_add, map_smul, smul_eq_mul]
    rw [mul_comm (2*y)⁻¹, mul_comm (2*v)⁻¹, ← div_eq_mul_inv, ← div_eq_mul_inv,
      ← mul_div_assoc, ← mul_div_assoc]
    exact (h f).2

#print axioms entry75ChordKaehler
end Q484.JointCrystal

