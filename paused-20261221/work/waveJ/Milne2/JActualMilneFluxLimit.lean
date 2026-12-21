import JActualMilneMeshLimit
namespace Q484.Spectral
open Filter Topology

theorem milneFluxLimit (boundary : ATG58Boundary71Plane25) {w M C : ℝ}
    (samples : ∀ δ : ℝ, 0 < δ →
      ∃ (S W : Finset (ℝ × ℝ)) (r b : ℕ) (rate flux : ℕ → ℝ),
      S.Nonempty ∧ (∀ v ∈ W, v ≠ 0) ∧ Tendsto rate atTop atTop ∧
      (∀ᶠ R : ℕ in atTop, milneNetworkSample S W (R ^ (r+2)) (b * R ^ (r+3))
        (rate R) ((R : ℝ) ^ (r+2) * (M + 2*δ*C)) C (flux R)) ∧
      ∀ᶠ R : ℕ in atTop, (R : ℝ) ^ (r+2) * w ≤ flux R + (R : ℝ) ^ (r+2) * (C*δ)) :
    w ≤ M := by
  apply milneMeshLimit (C := C)
  intro δ hδ
  obtain ⟨S,W,r,b,rate,flux,hs,hw,hr,ev,mesh⟩ := samples δ hδ
  obtain ⟨loss,small,price⟩ := milneFixedNetworkOfATG boundary S W hs hw r b rate
    (fun R => (R : ℝ) ^ (r+2) * (M + 2*δ*C)) flux C hr ev
  exact ⟨r,flux,loss,by simpa only [Nat.cast_pow] using small,mesh,price⟩

end Q484.Spectral
