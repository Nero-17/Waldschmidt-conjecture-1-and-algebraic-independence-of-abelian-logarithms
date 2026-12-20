import Q484.HeightFull.JetBaseValue
namespace Q484.Mixed
open MvPolynomial
variable {F K I U : Type} [Field F] [Field K] [Fintype I] {n : ℕ}

theorem directMixedJetMap (φ : F →+* K) (W : Fin n → I → MvPolynomial I F)
    (q : U → MvPolynomial I F) (u : U) (k : Fin n → ℕ) :
    MvPolynomial.map φ (mixedJetPoly W q u k) =
      mixedJetPoly (fun i j => MvPolynomial.map φ (W i j))
        (fun v => MvPolynomial.map φ (q v)) u k :=
  Q484.HeightFull.mixedJetPoly_map φ W q u k

theorem directMixedJetSeries {σ : Type} (φ : F →+* K) (W : Fin n → I → MvPolynomial I F)
    (q : U → MvPolynomial I F) (u : U) (k : Fin n → ℕ)
    (x : I → MvPowerSeries σ K) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (aeval x (MvPolynomial.map φ (mixedJetPoly W q u k))) =
      MvPowerSeries.coeff m (aeval x (mixedJetPoly (fun i j => MvPolynomial.map φ (W i j))
        (fun v => MvPolynomial.map φ (q v)) u k)) := by
  rw [directMixedJetMap]

#print axioms directMixedJetSeries
end Q484.Mixed
