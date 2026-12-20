import Q484.HeightFull.ActionLatticeCompact

namespace Q484.Height
open Filter Topology

private theorem sigma_noncollinear (Λ : ℤ × ℤ →+ ℂ) (hinj : Function.Injective Λ)
    {sigma : ℂ → ℂ} {quasi : ℤ × ℤ →+ ℂ} (hs : SigmaPeriods sigma Λ quasi)
    (r : ℝ) (hr : Λ (0,1) = r * Λ (1,0)) : False := by
  let v : ℕ → ℤ × ℤ := fun n => (-⌊(n:ℝ)*r⌋,n)
  let t : ℕ → ℝ := fun n => (n:ℝ)*r - ⌊(n:ℝ)*r⌋
  have ht (n : ℕ) : t n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le _), sub_le_iff_le_add.mpr
      (by rw [add_comm]; exact (Int.lt_floor_add_one _).le)⟩
  have hv (n : ℕ) : Λ (v n) = (t n : ℂ) * Λ (1,0) := by
    have he : v n = (-⌊(n:ℝ)*r⌋) • ((1,0) : ℤ × ℤ) + n • ((0,1) : ℤ × ℤ) := by
      ext <;> simp [v,zsmul_eq_mul,nsmul_eq_mul]
    rw [he,map_add,map_zsmul,map_nsmul,hr]
    simp only [t,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_intCast,zsmul_eq_mul,nsmul_eq_mul,Int.cast_neg]
    ring
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq ht
  have hlim : Tendsto (fun n => Λ (v (φ n))) atTop (𝓝 ((x:ℂ)*Λ (1,0))) := by
    simp only [hv]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hx).mul_const _
  let d := fun n => v (φ (n+1)) - v (φ n)
  have hlim' : Tendsto (fun n => Λ (d n)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Function.comp_def,d,map_sub,sub_self] using
        (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
    · refine Eventually.of_forall fun n => ?_
      change Λ (d n) ≠ 0
      intro he
      have h0 : d n = 0 := hinj (he.trans Λ.map_zero.symm)
      have heq : (φ (n+1) : ℤ) = (φ n : ℤ) := congrArg Prod.snd (sub_eq_zero.mp h0)
      exact (hφ (Nat.lt_succ_self n)).ne (Int.ofNat_inj.mp heq.symm)
  have hder : HasDerivAt sigma 1 0 := hs.one ▸ (hs.diff 0).hasDerivAt
  obtain ⟨n,hn⟩ := (hlim'.eventually ((hasDerivAt_iff_tendsto_slope.mp hder).eventually_ne
    one_ne_zero)).exists
  obtain ⟨_,_,h⟩ := hs.shift (d n)
  have hz : sigma (Λ (d n)) = 0 := by simpa [hs.zero] using h 0
  exact hn (by simp [slope_def_field,hz,hs.zero])

theorem action_lattice_sigma (Λ : ℤ × ℤ →+ ℂ) (hinj : Function.Injective Λ)
    {sigma : ℂ → ℂ} {quasi : ℤ × ℤ →+ ℂ} (hs : SigmaPeriods sigma Λ quasi) :
    ∃ C : Set ℂ, IsCompact C ∧ ∀ w, ∃ z ∈ C, ∃ a, w = z + Λ a := by
  apply action_lattice_compact
  intro h
  have hn : Λ (1,0) ≠ 0 := fun he =>
    one_ne_zero (α := ℤ) (congrArg Prod.fst (hinj (he.trans Λ.map_zero.symm)))
  have hm : (Λ (0,1) / Λ (1,0)).im = 0 := by
    rw [Complex.div_im]
    rw [mul_comm (Λ (0,1)).im,mul_comm (Λ (0,1)).re,← sub_div,h,zero_div]
  apply sigma_noncollinear Λ hinj hs (Λ (0,1) / Λ (1,0)).re
  have he : ((Λ (0,1) / Λ (1,0)).re : ℂ) = Λ (0,1) / Λ (1,0) := by
    apply Complex.ext <;> simp [hm]
  rw [he,div_mul_cancel₀ _ hn]

#print axioms action_lattice_sigma
end Q484.Height

