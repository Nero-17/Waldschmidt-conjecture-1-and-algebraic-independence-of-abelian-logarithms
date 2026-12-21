import Q484.HeightComplex.FactorModePeriod

namespace Q484.Height.ComplexFactor
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1200000
variable {d : ℕ} {I : Type} {K : I → Type}
abbrev AnalyticIndex {I : Type} (K : I → Type) := Option ((I × Fin 2) ⊕ Sigma K)
variable (e : AnalyticIndex K ≃ Fin d) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
  (b : I → Fin 2 → ℂ) (γ : ∀ i, K i → ℂ)

def logIndex (i : I) (t : Fin 2) := e (some (.inl (i,t)))
def centerIndex (i : I) (j : K i) := e (some (.inr ⟨i,j⟩))

def periodRow : AnalyticIndex K → ((Fin d → ℂ) →ₗ[ℂ] ℂ)
  | none => LinearMap.proj (e none)
  | some (.inl (i,t)) => b i t • LinearMap.proj (e none) +
      Ω t 0 • LinearMap.proj (logIndex e i 0) + Ω t 1 • LinearMap.proj (logIndex e i 1)
  | some (.inr ⟨i,j⟩) => γ i j • LinearMap.proj (e none) +
      modeTau • LinearMap.proj (centerIndex e i j)

def analyticMatrix : Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toMatrix' (LinearMap.pi (fun j => periodRow e Ω b γ (e.symm j)))

theorem analytic_apply (x : Fin d → ℂ) (j : AnalyticIndex K) :
    (analyticMatrix e Ω b γ *ᵥ x) (e j) = periodRow e Ω b γ j x := by
  rw [analyticMatrix, LinearMap.toMatrix'_mulVec]
  change periodRow e Ω b γ (e.symm (e j)) x = _
  rw [e.symm_apply_apply]

theorem analytic_log (x : Fin d → ℂ) (i : I) (r : Fin 2) :
    (analyticMatrix e Ω b γ *ᵥ x) (logIndex e i r) =
      b i r * x (e none) + (Ω *ᵥ (fun t => x (logIndex e i t))) r := by
  rw [logIndex, analytic_apply]
  simp [periodRow, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_assoc]

theorem analytic_center (x : Fin d → ℂ) (i : I) (j : K i) :
    (analyticMatrix e Ω b γ *ᵥ x) (centerIndex e i j) =
      γ i j * x (e none) + modeTau * x (centerIndex e i j) := by
  rw [centerIndex, analytic_apply]
  rfl

theorem tau_ne : modeTau ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

theorem analytic_unit (hΩ : IsUnit Ω.det) : IsUnit (analyticMatrix e Ω b γ).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  have hs : x (e none) = y (e none) := by
    have he := congrFun h (e none)
    rw [analytic_apply, analytic_apply] at he
    exact he
  funext k
  obtain ⟨_|(⟨i,r⟩|⟨i,j⟩),rfl⟩ := e.surjective k
  · exact hs
  · have v : Ω *ᵥ (fun t => x (logIndex e i t)) =
        Ω *ᵥ (fun t => y (logIndex e i t)) := by
      funext t
      have he := congrFun h (logIndex e i t)
      rw [analytic_log, analytic_log, hs] at he
      exact add_left_cancel he
    exact congrFun (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det Ω).mpr hΩ) v) r
  · have he := congrFun h (centerIndex e i j)
    rw [analytic_center, analytic_center, hs] at he
    exact mul_left_cancel₀ tau_ne (add_left_cancel he)

theorem analytic_entry (j : AnalyticIndex K) (k : Fin d) :
    analyticMatrix e Ω b γ (e j) k = periodRow e Ω b γ j (Pi.single k 1) := by
  rw [analyticMatrix, LinearMap.toMatrix'_apply]
  change periodRow e Ω b γ (e.symm (e j)) _ = _
  rw [e.symm_apply_apply]

theorem analytic_torus : modeTorColumns (analyticMatrix e Ω b γ) e := by
  intro i j k
  obtain ⟨a,rfl⟩ := e.surjective k
  rw [analytic_entry]
  rcases a with _ | (⟨l,r⟩ | ⟨l,u⟩) <;>
    simp [periodRow, Pi.single_apply, logIndex, centerIndex, e.injective.eq_iff]

theorem analytic_period (i : I) (r : Fin 2) (k : Fin d) :
    analyticMatrix e Ω b γ k (logIndex e i r) =
      (if k = logIndex e i 0 then Ω 0 r else 0) +
      (if k = logIndex e i 1 then Ω 1 r else 0) := by
  classical
  obtain ⟨a,rfl⟩ := e.surjective k
  rw [analytic_entry]
  rcases a with _ | (⟨l,t⟩ | ⟨l,u⟩)
  · simp [periodRow, Pi.single_apply, logIndex, e.injective.eq_iff]
  · by_cases h : l = i <;> fin_cases t <;> fin_cases r <;>
      simp [periodRow, Pi.single_apply, logIndex, e.injective.eq_iff, h]
  · simp [periodRow, Pi.single_apply, logIndex, centerIndex, e.injective.eq_iff]

end
end Q484.Height.ComplexFactor
