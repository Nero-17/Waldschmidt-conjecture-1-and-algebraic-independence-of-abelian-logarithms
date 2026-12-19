import Q484.CrystalFull.TransportLineFive

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve
variable {K E : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField E] [CharZero E] [IsUltrametricDist E] [CompleteSpace E]

theorem TransportLineFive.mapEndpoint (ι : K →+* E)
    (j : traceTransportBall K →+* traceTransportBall E) (hj : ∀ x, (j x : E) = ι x)
    {H : WeierstrassCurve (traceTransportBall K)} {d : Fin 5 → traceTransportBall K}
    {u : K} {T : Matrix (Fin 2) (Fin 2) E}
    (h : TransportLineFive (H.map j) (j ∘ d) (ι u) T) :
    let i := (traceTransportBall K).subtype
    let J := jetModelFive (i ∘ jetModelCoeffs H) (i ∘ d)
    TransportLineEndpoint ((J.c₄ * Polynomial.C (12 : K)⁻¹).map ι)
      ((J.c₆ * Polynomial.C (216 : K)⁻¹).map ι) (ι u) T := by
  have hc : (traceTransportBall E).subtype ∘ jetModelCoeffs (H.map j) =
      ι ∘ ((traceTransportBall K).subtype ∘ jetModelCoeffs H) := by
    funext k
    fin_cases k <;> exact hj _
  have hd : (traceTransportBall E).subtype ∘ (j ∘ d) =
      ι ∘ ((traceTransportBall K).subtype ∘ d) := funext fun k => hj (d k)
  unfold TransportLineFive at h
  dsimp only at h ⊢
  rw [hc, hd, ← jetModelFive_map, map_c₄, map_c₆] at h
  simp only [Polynomial.map_mul, Polynomial.map_C, map_inv₀, map_ofNat]
  exact h

#print axioms TransportLineFive.mapEndpoint
end Q484.CrystalFull
