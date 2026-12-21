import Q484.Katz.Entry77SplitEval
import Q484.CrystalFull.JetHeight
namespace Q484.Katz
open Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 1000000

theorem entry77CommonDenOfLE {U V F : Type} [Field F] (S : Subring F)
    (poly : U → MvPolynomial V F) (D H : U → ℕ) (b₀ r₀ d₀ k Dmax Hmax : ℕ)
    (hd : ∀ u, D u ≤ Dmax) (hh : ∀ u, H u ≤ Hmax) :
    let den := fun d h : ℕ => r₀^(d+h*k)*(h.factorial*d₀^h)
    (∀ u, C ((b₀*den (D u) (H u):ℕ):F) * poly u ∈ jetIntegral V S) →
    ∀ u, den (D u) (H u) ∣ den Dmax Hmax ∧
      C ((b₀*den Dmax Hmax:ℕ):F) * poly u ∈ jetIntegral V S := by
  intro den hint u
  have hdiv : den (D u) (H u) ∣ den Dmax Hmax :=
    Nat.mul_dvd_mul (pow_dvd_pow _ (Nat.add_le_add (hd u) (Nat.mul_le_mul_right k (hh u))))
      (Nat.mul_dvd_mul (Nat.factorial_dvd_factorial (hh u)) (pow_dvd_pow _ (hh u)))
  refine ⟨hdiv,?_⟩
  obtain ⟨t,ht⟩ := hdiv
  rw [ht,← mul_assoc,mul_comm _ t,Nat.cast_mul,map_mul,mul_assoc]
  exact (jetIntegral V S).mul_mem (jetIntegral_C S (jet_nat_mem S t)) (hint u)

theorem entry77CommonDen {U F : Type} [Field F]
    (q poly : U → MvPolynomial Entry77Vars F)
    (b₀ r₀ d₀ k E J₀ Dmax : ℕ) (W L P A₀ C₁ : ℝ)
    (hW : 0 ≤ W) (hL : 0 < L) (hc : 0 ≤ C₁) (hdeg : ∀ u, (q u).totalDegree ≤ Dmax) :
    let H := fun D : ℕ =>
      ⌈(W*(E*(D+(J₀+1)+1) : ℕ) + 40*(P+(A₀+C₁*((J₀:ℝ)+D))/40))/L⌉₊
    let den := fun D : ℕ => r₀^(D+H D*k)*((H D).factorial*d₀^(H D))
    (∀ u, C ((b₀*den (q u).totalDegree:ℕ):F) * poly u ∈
      jetIntegral _ (integralClosure ℤ F).toSubring) →
    ∀ u, H (q u).totalDegree ≤ H Dmax ∧ den (q u).totalDegree ∣ den Dmax ∧
      C ((b₀*den Dmax:ℕ):F) * poly u ∈ jetIntegral _ (integralClosure ℤ F).toSubring := by
  intro H den hint
  have hh (u : U) : H (q u).totalDegree ≤ H Dmax := by
    unfold H
    have hu := hdeg u
    gcongr
  intro u
  exact ⟨hh u,entry77CommonDenOfLE (integralClosure ℤ F).toSubring poly
    (fun v => (q v).totalDegree) (fun v => H (q v).totalDegree)
    b₀ r₀ d₀ k Dmax (H Dmax) hdeg hh hint u⟩
#print axioms entry77CommonDenOfLE
#print axioms entry77CommonDen
end Q484.Katz
