import Q484.SignedFull.DirectFinalJetPolynomialMass
import Q484.SignedFull.DirectFinalJetProductMass
import Q484.SignedFull.DirectFinalJetFieldMass

namespace Q484.Signed.Direct
open Q484.Crystal Q484.HeightGrid Q484.Mixed Q484.Local MvPolynomial
noncomputable section
set_option maxHeartbeats 2400000
variable {ι I J₀ C₀ F T Y : Type} [Field F] [CharZero F] [DecidableEq (Col I J₀)]
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [DecidableEq Y] {n : ℕ}

theorem finalJetProduct_mass (σ : F →ₐ[ℚ] ℂ) (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ)
    (row col : J₀ → I) (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : T → ι → F)
    (z : T → Y → ι × Fin 3 → F) (f : T → MvPolynomial (ι × Fin 3) F)
    (R B J d : ℕ) (H M D : ℝ)
    (hd : ∀ t, (f t).totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1) (hH : 0 ≤ H) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hp : ∀ t, nodeMass σ 1 (f t) ≤ H)
    (hmχ : ∀ i, nodeMass σ 1 (χ i) ≤ M) (hmq : ∀ i, nodeMass σ 1 (q₀ i) ≤ M)
    (hc : ∀ t i, ‖σ (c t i)‖ ≤ D) (hz : ∀ t y i, ‖σ (z t y i)‖ ≤ (B:ℝ)) :
    ∀ t i j, nodeMass σ R (productJet J (fun y k =>
      finalJetPolynomial curve u₀ n₀ row col χ q₀ label e (c t) (z t y) (f t) k) i j) ≤
      (((n:ℝ)+1)*(1+Fintype.card ((ι × Fin 3) ⊕ FinalParam I J₀ C₀) *
        ((6+D)*(2*(1+(n₀:ℝ)+M))) * ((d+J*4:ℕ):ℝ)))^J * H *
        ((max R (max B 1):ℕ):ℝ)^(d+J*4) := by
  intro t
  refine productJet_nodeMass σ R _ (by positivity) ?_
  intro y k hk
  refine finalJetPolynomialMass σ curve u₀ n₀ row col χ q₀ label e (c t) (z t y) (f t)
    R B J d H ((6+D)*(2*(1+(n₀:ℝ)+M))) (hd t) hχ hq (by positivity) ?_
    (finalJetField_mass σ curve u₀ n₀ row col χ q₀ label e (c t) hM hD hmχ hmq (hc t))
    (hz t y) k hk
  rw [jetNodeRename σ _ Sum.inl_injective]
  exact hp t

#print axioms finalJetProduct_mass
end
end Q484.Signed.Direct
