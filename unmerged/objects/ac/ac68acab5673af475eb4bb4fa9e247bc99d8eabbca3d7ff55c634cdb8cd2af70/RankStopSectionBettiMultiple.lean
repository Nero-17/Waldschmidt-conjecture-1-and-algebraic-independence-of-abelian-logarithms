import Q484.HeightFull.RankStopSectionBettiQ
namespace Q484.Height
open WeierstrassCurve.Affine
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
theorem rankStopSectionBettiMultiple (mult : ℕ) {K L I E : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [LinearOrder I] [AddCommGroup E]
    (W : WeierstrassCurve.Affine K) (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
    (Λ : ℤ × ℤ →+ ℂ) (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (N : ℕ) (hn : N ≠ 0) (ha : Nat.card (killedBy N (Point (W.baseChange L))) = N ^ 2)
    (π : E →+ (I → Point (W.baseChange L)))
    (P Q : E) (hQ : N • Q = P)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (row : ∀ v, (basis v).1 = coordinateKilledBy N I
      (algebraicBettiBasis W L exp Λ hexp hinj exactness N hn ha) (torsionProjection N π v))
    (z : I → ℂ) (hz : ∀ i, exp (z i) = complexPointEmbedding W L (π P i)) :
    ∃ a : I → ZMod N × ZMod N, ∀ b : PairIndex I → ZMod N,
      let Q' := mult • (Q + (basis.symm (a,b)).val)
      N • Q' = mult • P ∧ ∀ i, complexPointEmbedding W L (π Q' i) = exp ((mult • z i) / N) := by
  obtain ⟨a,h⟩ := rankStopSectionBettiQ W exp Λ hexp hinj exactness N hn ha π P Q hQ basis row z hz
  refine ⟨a, ?_⟩
  intro b Q'
  let y := Q + (basis.symm (a,b)).val
  change N • (mult • y) = _ ∧ _
  have hy : N • y = P := (h b).1
  refine ⟨by rw [smul_comm,hy], ?_⟩
  intro i
  have hi : complexPointEmbedding W L (π y i) = exp (z i / N) := (h b).2 i
  change complexPointEmbedding W L (π (mult • y) i) = _
  rw [map_nsmul,Pi.smul_apply,map_nsmul,hi,← map_nsmul,nsmul_eq_mul,nsmul_eq_mul,mul_div_assoc]
#print axioms rankStopSectionBettiMultiple
end Q484.Height

