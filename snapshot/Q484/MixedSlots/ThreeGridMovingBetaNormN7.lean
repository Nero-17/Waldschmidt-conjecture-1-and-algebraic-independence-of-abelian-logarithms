import Q484.MixedSlots.ThreeShiftFiniteSlopeN7
import Q484.PositiveSection.LetterGoodFiniteDen

namespace Q484.ChartPhysical
open NumberField IsDedekindDomain Q484.MixedSlots
open scoped NumberField

theorem threeGridMovingBetaAtN7 {K : Type} [NormedField K] [IsUltrametricDist K]
    [CharZero K] (N : ℕ) (x y u w a₁ a₃ b₂ βT βP βsum : K)
    (hne : x ≠ u) (ht : ‖(N:K)^4*βT‖ ≤ 1) (hp : ‖12*βP‖ ≤ 1)
    (hs : ‖(N:K)^4*((y-w)/(x-u))‖ ≤ 1)
    (law : βsum = βT + βP - ((2*y+a₁*x+a₃)-(2*w+a₁*u+a₃)) /
      (2*((x+b₂/12)-(u+b₂/12)))) :
    ‖((12*N^4:ℕ):K)*(βsum+a₁/2)‖ ≤ 1 := by
  rw [threeShiftFiniteSlopeEqN7 x y u w a₁ a₃ b₂ hne] at law
  have mul {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb
  have h12 : ‖(12:K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 12
  have hN : ‖(N:K)^4‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K N)
  rw [law, ← sub_sub, sub_add_cancel]
  push_cast
  rw [show 12*(N:K)^4*(βT+βP-(y-w)/(x-u)) =
      12*((N:K)^4*βT)+(N:K)^4*(12*βP)+ -(12*((N:K)^4*((y-w)/(x-u)))) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (mul h12 ht) (mul hN hp))) (by rw [norm_neg]; exact mul h12 hs))

theorem threeGridMovingBetaNormN7 {F A ι : Type} [Field F] [NumberField F]
    (N : ℕ) (recv : Set (FinitePlace F)) (exc : FinitePlace F → Finset A)
    (z : A → ι → F)
    {M : FinitePlace F → Type} [∀ v, NormedField (M v)]
    [∀ v, IsUltrametricDist (M v)] [∀ v, CharZero (M v)]
    (e : ∀ v, F →+* M v) (he : ∀ v a, ‖e v a‖ = v a)
    (data : ∀ v ∉ recv, ∀ g, g ∉ exc v → ∀ i,
      ∃ x y u w a₁ a₃ b₂ βT βP βsum : M v,
        x ≠ u ∧ ‖(N:M v)^4*βT‖ ≤ 1 ∧ ‖12*βP‖ ≤ 1 ∧
        ‖(N:M v)^4*((y-w)/(x-u))‖ ≤ 1 ∧
        βsum = βT + βP - ((2*y+a₁*x+a₃)-(2*w+a₁*u+a₃)) /
          (2*((x+b₂/12)-(u+b₂/12))) ∧ e v (z g i) = βsum+a₁/2) :
    ∀ v ∉ recv, ∀ g, g ∉ exc v → ∀ i,
      v.maximalIdeal.valuation F (((12*N^4:ℕ):F) * z g i) ≤ 1 := by
  intro v hv g hg i
  obtain ⟨x,y,u,w,a₁,a₃,b₂,βT,βP,βsum,hne,ht,hp,hs,law,hz⟩ := data v hv g hg i
  have h : FinitePlace.mk v.maximalIdeal (((12*N^4:ℕ):F) * z g i) ≤ 1 := by
    rw [FinitePlace.mk_maximalIdeal, ← he, map_mul, map_natCast, hz]
    exact threeGridMovingBetaAtN7 N x y u w a₁ a₃ b₂ βT βP βsum hne ht hp hs law
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h
  exact (WithZeroMulInt.toNNReal_le_one_iff
    (HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal)).mp (by exact_mod_cast h)

#print axioms threeGridMovingBetaNormN7
end Q484.ChartPhysical
