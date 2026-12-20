import Q484.SignedFull.DirectMixedJetMap
import Q484.SignedFull.DirectJetPower
import Q484.HeightFull.ChosenPhysicalChartSum
namespace Q484.Signed.Direct
open Q484.Readout Q484.Mixed Q484.PositiveSection MvPolynomial
open scoped Classical
noncomputable section
variable {V F K : Type} [Field F] [Field K] [CharZero K] {d : ℕ} [Fintype V]

theorem directRawJet_eval (σ : F →+* K) (W : Fin d → V → MvPolynomial V F)
    (x : V → F) (g : V → MvPowerSeries (Fin d) K)
    (h0 : ∀ i, MvPowerSeries.constantCoeff (g i) = σ (x i))
    (hw : ∀ i j, eval₂Hom (MvPowerSeries.C.comp σ) g (W i j) = MvPowerSeries.pderiv i (g j))
    (p : MvPolynomial V F) (k : Fin d → ℕ) :
    σ (algebraicJet (fun i q => ∑ j, W i j * pderiv j q) (eval x) p k) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
        (eval₂Hom (MvPowerSeries.C.comp σ) g p) := by
  have comm (f : MvPolynomial V F) :
      eval₂Hom (MvPowerSeries.C.comp σ) g f = aeval g (MvPolynomial.map σ f) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp; rfl
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | mul_X _ i ih => rw [map_mul,ih,map_mul,map_X,map_mul,aeval_X]; simp
  have hW (i j) : aeval g (MvPolynomial.map σ (W i j)) = MvPowerSeries.pderiv i (g j) :=
    (comm _).symm.trans (hw i j)
  rw [comm, mixedJetPoly_power _ (fun _ : Unit => MvPolynomial.map σ p) g hW () k]
  have step := Q484.HeightFull.mixedJetPoly_map σ W (fun _ : Unit => p) () k
  rw [← step]
  have ev (f : MvPolynomial V F) : aeval (fun j => σ (x j)) (MvPolynomial.map σ f) = σ (eval x f) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | mul_X _ i ih => rw [map_mul,map_mul,ih,map_X,aeval_X,map_mul,eval_X,map_mul]
  simp only [h0,ev,mixedJetPoly,zeroWordSum,algebraicJet,wordCoefficient,map_sum,
    apply_ite,map_zero,map_natCast,map_mul,map_inv₀,map_C,aeval_C,div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [mul_comm]
#print axioms directRawJet_eval
end
end Q484.Signed.Direct
