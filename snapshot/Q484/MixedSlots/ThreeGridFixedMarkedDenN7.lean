import Q484.MixedSlots.ThreeGridMovingBetaNormN7
import Q484.Readout.ConstantDen
import Q484.Division.IntegralNorm

namespace Q484.ChartPhysical
open NumberField IsDedekindDomain Q484.MixedSlots
open scoped NumberField

theorem threeGridMarkedDenN7 {K ι : Type} [Field K] [NumberField K] [Fintype ι]
    (βP : ι → K) :
    ∃ a : ℕ, 0 < a ∧ ∀ (C : Type) [NormedField C] [IsUltrametricDist C]
      (σ : K →+* C) (i : ι), ‖(a:C) * σ (βP i)‖ ≤ 1 := by
  obtain ⟨b,hb,h⟩ := Q484.Criterion.common_denominator βP
  let I : Ideal (𝓞 K) := Ideal.span {b}
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hb
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp
    (show (I.absNorm : 𝓞 K) ∈ Ideal.span {b} from Ideal.absNorm_mem I)
  have hm := congrArg (algebraMap (𝓞 K) K) hd
  rw [map_natCast, map_mul] at hm
  refine ⟨I.absNorm, Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI), ?_⟩
  intro C _ _ σ i
  obtain ⟨z,hz⟩ := h i
  rw [← map_natCast σ, ← map_mul, hm, mul_comm _ (algebraMap (𝓞 K) K d),
    mul_assoc, hz, ← map_mul]
  exact Q484.Division.integral_norm_le_one σ (d*z)

theorem threeGridFixedMarkedDenN7 {K ι : Type} [Field K] [NumberField K] [Fintype ι]
    (βP : ι → K) :
    ∃ a : ℕ, 0 < a ∧ ∀ (F A : Type) [Field F] [NumberField F] (σ : K →+* F)
      (N : ℕ) (recv : Set (FinitePlace F)) (exc : FinitePlace F → Finset A)
      (z : A → ι → F)
      (M : FinitePlace F → Type) [∀ v, NormedField (M v)]
      [∀ v, IsUltrametricDist (M v)] [∀ v, CharZero (M v)]
      (e : ∀ v, F →+* M v) (_ : ∀ v t, ‖e v t‖ = v t),
      (∀ v ∉ recv, ∀ g, g ∉ exc v → ∀ i,
        ∃ x y u w a₁ a₃ b₂ βT βsum : M v,
          x ≠ u ∧ ‖(N:M v)^4*βT‖ ≤ 1 ∧
          ‖(N:M v)^4*((y-w)/(x-u))‖ ≤ 1 ∧
          βsum = βT + e v (σ (βP i)) - ((2*y+a₁*x+a₃)-(2*w+a₁*u+a₃)) /
            (2*((x+b₂/12)-(u+b₂/12))) ∧ e v (z g i) = βsum+a₁/2) →
      ∀ v ∉ recv, ∀ g, g ∉ exc v → ∀ i,
        v.maximalIdeal.valuation F (((a*(12*N^4):ℕ):F) * z g i) ≤ 1 := by
  obtain ⟨a,ha,small⟩ := threeGridMarkedDenN7 βP
  refine ⟨a,ha,?_⟩
  intro F A _ _ σ N recv exc z M _ _ _ e he data v hv g hg i
  rw [Nat.cast_mul, mul_comm (a:F), mul_assoc]
  refine threeGridMovingBetaNormN7 N recv exc (fun g i => (a:F)*z g i)
    e he ?_ v hv g hg i
  intro s hs t ht j
  obtain ⟨x,y,u,w,a₁,a₃,b₂,βT,βsum,hne,hT,hS,law,hz⟩ := data s hs t ht j
  have mul (n : ℕ) {b : M s} (hb : ‖b‖ ≤ 1) : ‖(n:M s)*b‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one (M s) n)).trans hb
  refine ⟨x,a*y,u,a*w,a*a₁,a*a₃,b₂,a*βT,a*e s (σ (βP j)),a*βsum,hne,?_,?_,?_,?_,?_⟩
  · rw [mul_left_comm]
    exact mul a hT
  · simpa only [Nat.cast_ofNat, RingHom.comp_apply] using mul 12 (small (M s) ((e s).comp σ) j)
  · rw [← mul_sub, mul_div_assoc, mul_left_comm]
    exact mul a hS
  · rw [law, mul_sub, mul_add, ← mul_div_assoc]
    congr 2
    <;> ring
  · rw [map_mul, map_natCast, hz]
    ring

#print axioms threeGridMarkedDenN7
#print axioms threeGridFixedMarkedDenN7
end Q484.ChartPhysical
