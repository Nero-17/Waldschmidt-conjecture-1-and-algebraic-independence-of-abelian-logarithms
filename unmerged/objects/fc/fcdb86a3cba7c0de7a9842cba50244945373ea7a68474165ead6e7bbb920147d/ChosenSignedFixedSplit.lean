import Q484.HeightFull.ChosenSignedFixedActual
import Q484.HeightFull.ChosenSignedPointEnvelope
import Q484.SignedFull.DirectPsiSplitDegree
import Q484.HeightComplex.GridNodeMass
namespace Q484.Signed.Direct
open Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial NumberField Q484.Mixed
open Q484.HeightGrid Q484.Smooth Q484.Arch Q484.Crystal
variable {F I J₀ U Y : Type} [NormedField F] [NumberField F] [DecidableEq (Col I J₀)]
    [DecidableEq Y] {n : ℕ}
set_option maxHeartbeats 1600000
theorem finalJetFixed_split_cost [Fintype I] [Fintype J₀]
    (re : Fin n ≃ Col I J₀) (c : Fin 2 → F)
    (q : U → MvPolynomial (ChosenGenerator I J₀) F) (m : U → ChosenGenerator I J₀ →₀ ℕ)
    (z : Y → Fin 2 × Fin 3 → F) (J d : ℕ) (B M : ℝ) {den N : ℕ}
    (hden : den ≠ 0) (hN : 0 < N)
    (hc : ∀ j, ∃ w : 𝓞 F, (den:F)*c j = algebraMap (𝓞 F) F w)
    (hB : ∀ σ : F →ₐ[ℚ] ℂ, ∀ j, ‖σ (c j)‖ ≤ B)
    (hd : ∀ u, (q u).totalDegree ≤ d) (hm : ∀ u, m u ∈ (q u).support)
    (hz : ∀ y i, IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,0)) ∧
      IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,1)) ∧ IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,2)))
    (hM : ∀ (σ : F →+* ℂ) y i, ‖σ (z y i)‖ ≤ M) :
    let f := fun u => psiFixedPoly F (m u)
    let R := Real.log ((12*N^4:ℕ):ℝ) + Real.log (max 1 M)
    let fixed := fun u y => aeval (finalJetFixedFamily re (z y) c) (f u)
    let coeffs := fun u y (k : Fin n → ℕ) =>
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) (fixed u y)
    (∀ (σ : F →ₐ[ℚ] ℂ) u y (k : Fin n → ℕ), (∑ i, k i) ≤ J →
      ‖σ (coeffs u y k)‖ ≤ (((n:ℝ)+1)*(1+Fintype.card (Fin 2 × Fin 3) * (6+B) *
        ((d+J*2:ℕ):ℝ)))^J * 1 * (max M 1)^(d+J*2)) ∧
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ normalizedLogNorm D ≤
      zeroWordHeight (Fin 2 × Fin 3) n J d 2 0 (Real.log den + Real.log (max 1 (7+B))) +
      R * ↑(d + J*2) + Real.log (((↑(d + J*2) : ℝ) + 1)^Fintype.card (Fin 2 × Fin 3)) ∧
      ∀ u i j, IdealClears D (productJet J (coeffs u) i j) := by
  intro f R
  have hf : jointEnvelope (K:=F) (fun a => ∃ u k, (f u).coeff k = a) 0 := by
    have hh := principal_joint_envelope (K:=F) (fun a => ∃ u k, (f u).coeff k = a) 1 one_ne_zero 1
    simp only [Nat.cast_one,Real.log_one,max_self,add_zero] at hh
    apply hh
    · rintro _ ⟨u,k,rfl⟩
      exact (psiFixedPoly_clear F (m u) k).restrict le_top
    · rintro _ ⟨u,k,rfl⟩ σ
      rw [show f u = monomial (psiFixedIndex (m u)) (1:F) from rfl,coeff_monomial]
      split <;> simp
  refine finalJetFixed_actual_cost re c f z J d 0 R 1 B M hden hc hB
    (fun u => (psiSplit_degrees (q u) (m u) (hm u)).2.trans (hd u)) hf
    (signed_point_envelope z (den:=12*N^4) (by positivity) hz M hM) ?_ (fun σ => hM σ.toRingHom)
  intro σ u
  rw [gridNodeSimplex,show f u = monomial (psiFixedIndex (m u)) (1:F) from rfl,map_monomial,map_one]
  exact (simplexMass_monomial _ _).trans (by simp)
#print axioms finalJetFixed_split_cost
end Q484.Signed.Direct
