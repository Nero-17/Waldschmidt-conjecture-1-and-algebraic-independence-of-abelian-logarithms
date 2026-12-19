import Q484.CrystalFull.JetHeightJoint
import Mathlib

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth
open scoped NumberField nonZeroDivisors
variable {K I : Type*} [Field K] [NumberField K]

theorem jetField_clear {J : Type*} [Finite J] (v : J → K) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, (d : K) * v i ∈ (integralClosure ℤ K).toSubring := by
  classical
  letI := Fintype.ofFinite J
  obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ Finset.univ v
  let M : Ideal (𝓞 K) := Ideal.span {a.val}
  have hm : M ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (nonZeroDivisors.ne_zero a.property)
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp
    (show (M.absNorm : 𝓞 K) ∈ Ideal.span {a.val} from Ideal.absNorm_mem M)
  refine ⟨M.absNorm, Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hm), ?_⟩
  intro i
  obtain ⟨b,hb⟩ := ha i (Finset.mem_univ _)
  rw [Algebra.smul_def] at hb
  have eq : (M.absNorm : K) * v i = algebraMap (𝓞 K) K (c*b) := by
    rw [← map_natCast (algebraMap (𝓞 K) K), hc, map_mul, map_mul, hb]
    ac_rfl
  rw [eq]
  exact (c*b).property

theorem jetField_polys [Finite I] (P : I → MvPolynomial I K) (u : K) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, C ((d : K)*u) * P i ∈
      jetIntegral I (integralClosure ℤ K).toSubring := by
  classical
  obtain ⟨d,hd,h⟩ := jetField_clear
    (fun j : Σ i, ↥(P i).support => u * (P j.1).coeff j.2.val)
  refine ⟨d,hd,?_⟩
  intro i m
  rw [coeff_C_mul,mul_assoc]
  by_cases hm : m ∈ (P i).support
  · exact h ⟨i,⟨m,hm⟩⟩
  · rw [notMem_support_iff.mp hm,mul_zero,mul_zero]
    exact (integralClosure ℤ K).toSubring.zero_mem

theorem jetField_poly (P : MvPolynomial I K) :
    ∃ b : ℕ, 0 < b ∧ C (b : K) * P ∈ jetIntegral I (integralClosure ℤ K).toSubring := by
  classical
  obtain ⟨b,hb,h⟩ := jetField_clear (fun j : ↥P.support => P.coeff j.val)
  refine ⟨b,hb,?_⟩
  intro m
  rw [coeff_C_mul]
  by_cases hm : m ∈ P.support
  · exact h ⟨m,hm⟩
  · rw [notMem_support_iff.mp hm,mul_zero]
    exact (integralClosure ℤ K).toSubring.zero_mem

theorem jetField_fixed [Finite I]
    (D : Derivation K (MvPolynomial I K) (MvPolynomial I K)) (u : K) (Δ : Polynomial K) :
    ∃ d r : ℕ, 0 < d ∧ 0 < r ∧
      (r : K) * (Δ.eval 0)⁻¹ ∈ (integralClosure ℤ K).toSubring ∧
      ∀ i, C ((d : K)*u) * D (X i) ∈ jetIntegral I (integralClosure ℤ K).toSubring := by
  obtain ⟨r,hr,h⟩ := jetField_clear (fun _ : Unit => (Δ.eval 0)⁻¹)
  obtain ⟨d,hd,hD⟩ := jetField_polys (fun i : I => D (X i)) u
  exact ⟨d,r,hd,hr,h (),hD⟩

end Q484.CrystalFull
