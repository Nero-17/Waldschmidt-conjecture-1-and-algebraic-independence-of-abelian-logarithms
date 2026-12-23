import JActualAppNodeEnds
namespace Q484.Spectral
open Real
open scoped Classical
set_option maxHeartbeats 1700000
theorem recovery077 {s d : ℕ} {U : ℝ} {Γ : Type*} (F : StationFamily s U Γ)
    {C H : Type} [Fintype C] [Fintype H]
    (γ : Γ) (law : wireLaw (F.projected γ) (extendedPosition s U) F.scale)
    (c h : ℝ) (hc : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (hh : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (f : GaussianInt →+* ℂ) (l m r : ℕ) (z : ℂ) (hz : z ≠ 0)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) (Polynomial GaussianInt))
    (R : Matrix (C × H) (EndIndex s d) (Polynomial GaussianInt))
    (L : Matrix (EndIndex s d) (C × H) (Polynomial GaussianInt)) :
    let V := chainFactor (fun u i => (M u i).map (gaussianEval f m z))
      (R.map (gaussianEval f r z)) (L.map (gaussianEval f l z))
    (∀ i j, z^r * (R.map (gaussianEval f r z)) i j = Polynomial.eval₂RingHom f z (R i j)) ∧
    (∀ i j, z^l * (L.map (gaussianEval f l z)) i j = Polynomial.eval₂RingHom f z (L i j)) ∧
    (F.projected γ).value (transferInput s d C H) (V (.inr false)) ≤ 1 ∧
    (F.projected γ).value (transferInput s d C H) (V (.inr true)) ≤
      exp (edgeExpense s (stationAbscissa s U) U c h s * log 2 / F.scale) := by
  intro V
  have cancel (n : ℕ) (p : Polynomial GaussianInt) :
      z^n * gaussianEval f n z p = Polynomial.eval₂RingHom f z p := by
    rw [gaussianEval, zpow_neg, zpow_natCast, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n hz), one_mul]
  exact ⟨fun i j => cancel r (R i j), fun i j => cancel l (L i j),
    actualNodeEnds29 F γ law c h hc hh f l m r z M R L⟩
#print axioms recovery077
end Q484.Spectral
