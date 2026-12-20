import Q484.SignedFull.DirectPsiRawEndpoint
namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.HeightGrid Q484.Readout Q484.Height.MarkedProjection
variable {I J F K : Type} [Field F] [NormedField K]
theorem rawPsiPoint_recv (x : ChosenGenerator I J → F) (σ : F →+* K)
    (c : I → F) (row col : J → I) (u : I → Fin 3 → F) (ρ : J → Bool → F)
    {p U : ℝ} (hp : 2 ≤ p) (hU : 0 ≤ U)
    (hx : ∀ a, ‖σ (x (.inl a))‖ ≤ Real.exp U)
    (hz : ∀ i r, ‖σ (x (.inr (.inl (.inr i,r))))‖ ≤ Real.exp U)
    (hu : ∀ i r, ‖σ (u i r)‖ ≤ Real.exp U)
    (hρ : ∀ j s, ‖σ (ρ j s)‖ ≤ Real.exp U)
    (hu₀ : ∀ i, ‖σ (u i 0)‖ ≤ p^6)
    (hc : ∀ i, p^12 ≤ ‖σ ((c i)⁻¹)‖) (j : PsiGenerator I J) :
    ‖σ (rawPsiPoint x c row col u ρ j)‖ ≤ Real.exp U := by
  rcases j with (a | (⟨a,r⟩ | ⟨j,s⟩)) | j
  · exact hx a
  · cases a with
    | inl i => exact hu i (![2,0,1] r)
    | inr i => exact hz i r
  · exact hρ j s
  · rw [rawPsiPoint,map_inv₀,map_sub,norm_inv]
    apply le_trans _ (Real.one_le_exp hU)
    apply inv_le_one_of_one_le₀
    have h6 : 2 ≤ p^6 := hp.trans (le_self_pow₀ (by linarith) (by decide))
    have h12 : p^6 + 1 ≤ p^12 := by
      rw [show (12:ℕ) = 6 * 2 by decide, pow_mul]
      nlinarith
    have h := norm_sub_norm_le (σ ((c (col j))⁻¹)) (σ (u (row j) 0))
    rw [norm_sub_rev] at h
    linarith [hu₀ (row j), hc (col j)]
end Q484.Signed.Direct
namespace Q484.Signed.Direct
variable {F K : Type} [Field F] [NormedField K]
theorem rawPsiTorus_recv (σ : F →+* K) (s tor : F) {U : ℝ}
    (hs : ‖σ s‖ ≤ Real.exp U) (hi : ‖σ (s⁻¹)‖ ≤ Real.exp U)
    (ht : ‖σ tor‖ = 1) :
    ‖σ (s * tor)‖ ≤ Real.exp U ∧ ‖σ ((s * tor)⁻¹)‖ ≤ Real.exp U := by
  rw [mul_inv_rev, map_mul, map_mul, norm_mul, norm_mul, map_inv₀ σ tor,
    norm_inv, ht, inv_one, mul_one, one_mul]
  exact ⟨hs,hi⟩
end Q484.Signed.Direct
