import Q484.Katz.Entry77CommonDen
import Q484.Smooth.SimplexMass
namespace Q484.Katz
open Q484.CrystalFull Q484.Smooth MvPolynomial
set_option maxHeartbeats 1400000

theorem entry77CommonDenMassOfDvd {V F : Type} [Field F]
    (poly : MvPolynomial V F) (ψ : F →+* ℂ) {b₀ den common : ℕ}
    (hp : 0 < den) (hd : den ∣ common) :
    simplexMass (MvPolynomial.map ψ (C ((b₀*common:ℕ):F)*poly)) ≤
      simplexMass (MvPolynomial.map ψ (C ((b₀*den:ℕ):F)*poly)) * (common:ℝ) := by
  obtain ⟨t,ht⟩ := hd
  have ht' : (t:ℝ) ≤ (common:ℝ) := Nat.cast_le.mpr
    ((Nat.le_mul_of_pos_left t hp).trans_eq ht.symm)
  have he : C ((b₀*common:ℕ):F)*poly =
      (C ((b₀*den:ℕ):F)*poly) * C (t:F) := by
    rw [ht,← mul_assoc,Nat.cast_mul (b₀*den) t,map_mul]
    ring
  rw [he,map_mul,map_C,map_natCast]
  refine (simplexMass_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (simplexMass_nonneg _))
  refine (simplexMass_C _).trans ?_
  rw [map_natCast,Complex.norm_natCast]
  exact ht'

theorem entry77CommonDenMass {U F : Type} [Field F]
    (q poly : U → MvPolynomial Entry77Vars F)
    (b₀ r₀ d₀ k E J₀ Dmax : ℕ) (W L P A₀ C₁ C₀ : ℝ)
    (hW : 0 ≤ W) (hL : 0 < L) (hc : 0 ≤ C₁) (hC : 0 ≤ C₀)
    (hdeg : ∀ u, (q u).totalDegree ≤ Dmax) :
    let H := fun D : ℕ =>
      ⌈(W*(E*(D+(J₀+1)+1) : ℕ) + 40*(P+(A₀+C₁*((J₀:ℝ)+D))/40))/L⌉₊
    let den := fun D : ℕ => r₀^(D+H D*k)*((H D).factorial*d₀^(H D))
    let cost := fun D : ℕ => (H D:ℝ)*Real.log ((H D:ℝ)+2)+C₀*((D:ℝ)+H D)
    (∀ u, C ((b₀*den (q u).totalDegree:ℕ):F) * poly u ∈
      jetIntegral _ (integralClosure ℤ F).toSubring) →
    (∀ u, 0 < den (q u).totalDegree) →
    (∀ u (ψ : F →+* ℂ), simplexMass (MvPolynomial.map ψ
      (C ((b₀*den (q u).totalDegree:ℕ):F) * poly u)) ≤
        simplexMass (MvPolynomial.map ψ (C (b₀:F) * q u)) * Real.exp (2*cost (q u).totalDegree)) →
    ∀ u, H (q u).totalDegree ≤ H Dmax ∧ den (q u).totalDegree ∣ den Dmax ∧
      C ((b₀*den Dmax:ℕ):F) * poly u ∈ jetIntegral _ (integralClosure ℤ F).toSubring ∧
      ∀ ψ : F →+* ℂ, simplexMass (MvPolynomial.map ψ (C ((b₀*den Dmax:ℕ):F) * poly u)) ≤
        simplexMass (MvPolynomial.map ψ (C (b₀:F) * q u)) * Real.exp (2*cost Dmax) * (den Dmax:ℝ) := by
  intro H den cost hint hp hm u
  obtain ⟨hh,hd,hi⟩ := entry77CommonDen q poly b₀ r₀ d₀ k E J₀ Dmax W L P A₀ C₁ hW hL hc hdeg hint u
  refine ⟨hh,hd,hi,?_⟩
  intro ψ
  refine (entry77CommonDenMassOfDvd (b₀:=b₀) (poly u) ψ (hp u) hd).trans
    (mul_le_mul_of_nonneg_right ((hm u ψ).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (simplexMass_nonneg _))) (Nat.cast_nonneg _))
  have hH : (H (q u).totalDegree:ℝ) ≤ (H Dmax:ℝ) := Nat.cast_le.mpr hh
  have hx := hdeg u
  have hl : 0 ≤ Real.log ((H (q u).totalDegree:ℝ)+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (H (q u).totalDegree)])
  unfold cost
  gcongr
#print axioms entry77CommonDenMass
end Q484.Katz
