import Q484.Spectral.StationLast
import Q484.Spectral.EndpointFactor
import Q484.Spectral.GaussianLaurent
namespace Q484.Spectral
open Real
open scoped Classical
set_option maxHeartbeats 1700000
theorem actualNodeEnds29 {s d : ℕ} {U : ℝ} {Γ : Type*} (F : StationFamily s U Γ)
    {C H : Type} [Fintype C] [Fintype H]
    (γ : Γ) (law : wireLaw (F.projected γ) (extendedPosition s U) F.scale)
    (c h : ℝ) (hc : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (hh : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (f : GaussianInt →+* ℂ) (l m r : ℕ) (z : ℂ)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) (Polynomial GaussianInt))
    (R : Matrix (C × H) (EndIndex s d) (Polynomial GaussianInt))
    (L : Matrix (EndIndex s d) (C × H) (Polynomial GaussianInt)) :
    let V := chainFactor (fun u i => (M u i).map (gaussianEval f m z))
      (R.map (gaussianEval f r z)) (L.map (gaussianEval f l z))
    (F.projected γ).value (transferInput s d C H) (V (.inr false)) ≤ 1 ∧
    (F.projected γ).value (transferInput s d C H) (V (.inr true)) ≤
      exp (edgeExpense s (stationAbscissa s U) U c h s * log 2 / F.scale) := by
  intro V
  let Q := F.projected γ
  constructor
  · exact endpointFactorCost (fun u i => (M u i).map (gaussianEval f m z))
      (R.map (gaussianEval f r z)) (L.map (gaussianEval f l z))
      (Q.value (transferInput s d C H)) (Q.value (fun _ => Unit))
      (Q.mono _ _) (Q.unit _ one_ne_zero)
  · exact F.last γ law c h hc hh (fun u i => (M u i).map (gaussianEval f m z))
      (R.map (gaussianEval f r z)) (L.map (gaussianEval f l z))
#print axioms actualNodeEnds29
end Q484.Spectral
