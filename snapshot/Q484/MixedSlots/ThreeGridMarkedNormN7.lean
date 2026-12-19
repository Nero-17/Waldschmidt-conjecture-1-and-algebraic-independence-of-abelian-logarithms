import Q484.MixedSlots.ThreeGridMovingBetaNormN7
namespace Q484.ChartPhysical
open NumberField IsDedekindDomain
open scoped NumberField

theorem threeGridMarkedNormAtN7 {K : Type} [NormedField K] [IsUltrametricDist K]
    [CharZero K] (a N : ℕ) (βT βP slope βsum : K)
    (ht : ‖12*(N:K)^4*βT‖ ≤ 1) (hp : ‖(a:K)*βP‖ ≤ 1)
    (hs : ‖(a:K)*12*(N:K)^4*slope‖ ≤ 1)
    (law : βsum = βT + βP - slope) :
    ‖((a*(12*N^4):ℕ):K)*βsum‖ ≤ 1 := by
  have mul {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  have h12 : ‖12*(N:K)^4‖ ≤ 1 := by
    have h := IsUltrametricDist.norm_natCast_le_one K (12*N^4)
    push_cast at h
    exact h
  rw [law]
  push_cast
  rw [show (a:K)*(12*(N:K)^4)*(βT+βP-slope) =
    (a:K)*(12*(N:K)^4*βT) + 12*(N:K)^4*((a:K)*βP) + -((a:K)*12*(N:K)^4*slope) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (mul (IsUltrametricDist.norm_natCast_le_one K a) ht) (mul h12 hp)))
      (by rw [norm_neg]; exact hs))

theorem threeGridMarkedNormN7 {F A ι : Type} [Field F] [NumberField F]
    (a N : ℕ) (recv : Set (FinitePlace F)) (exc : FinitePlace F → Finset A)
    (z : A → ι → F)
    {M : FinitePlace F → Type} [∀ v, NormedField (M v)]
    [∀ v, IsUltrametricDist (M v)] [∀ v, CharZero (M v)]
    (e : ∀ v, F →+* M v) (he : ∀ v x, ‖e v x‖ = v x)
    (data : ∀ v ∉ recv, ∀ g, g ∉ exc v → ∀ i,
      ∃ βT βP slope : M v, ‖12*(N:M v)^4*βT‖ ≤ 1 ∧ ‖(a:M v)*βP‖ ≤ 1 ∧
        ‖(a:M v)*12*(N:M v)^4*slope‖ ≤ 1 ∧ e v (z g i) = βT + βP - slope) :
    ∀ v ∉ recv, ∀ g, g ∉ exc v → ∀ i,
      v.maximalIdeal.valuation F (((a*(12*N^4):ℕ):F) * z g i) ≤ 1 := by
  intro v hv g hg i
  obtain ⟨t,p,s,ht,hp,hs,law⟩ := data v hv g hg i
  have h : FinitePlace.mk v.maximalIdeal (((a*(12*N^4):ℕ):F) * z g i) ≤ 1 := by
    rw [FinitePlace.mk_maximalIdeal, ← he, map_mul, map_natCast]
    exact threeGridMarkedNormAtN7 a N t p s _ ht hp hs law
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h
  exact (WithZeroMulInt.toNNReal_le_one_iff
    (HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal)).mp (by exact_mod_cast h)
#print axioms threeGridMarkedNormAtN7
#print axioms threeGridMarkedNormN7
end Q484.ChartPhysical
