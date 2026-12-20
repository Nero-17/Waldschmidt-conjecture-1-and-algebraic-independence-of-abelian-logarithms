import Q484.HeightFull.ChosenPowerExp
import Q484.HeightFull.ChosenPowerChart
namespace Q484.HeightGrid
open Q484.Crystal Q484.CrystalFull Q484.Signed.Direct MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I J F K : Type} [Field F] [NormedField K] [CharZero K] {d : ℕ}
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem chosenPowerODE (φ : F →+* K) (x : ChosenGenerator I J → K) (n g₂ : F)
    (u : Fin d → Col I J → K) (l : Fin d) (a : ChosenGenerator I J) :
    let b := chosenPowerChart x (φ n) (φ g₂) u
    aeval b (∑ t, C (u l t) * MvPolynomial.map φ (chosenGeneratorField n g₂ t a)) =
      MvPowerSeries.pderiv l (b a) := by
  intro b
  have hf (i : I ⊕ (Fin 2 ⊕ Fin 2)) : φ (chosenFactor n i) = chosenFactor (φ n) i := by
    cases i <;> simp [chosenFactor]
  have hi (p : Prop) [Decidable p] (a : MvPolynomial (ChosenGenerator I J) F) :
      aeval b (MvPolynomial.map φ (if p then a else 0)) =
      if p then aeval b (MvPolynomial.map φ a) else 0 := by split <;> simp
  have hc (a : K) : algebraMap K (MvPowerSeries (Fin d) K) a = MvPowerSeries.C a := rfl
  rcases a with ⟨⟩ | (⟨i,r⟩|⟨j,s⟩)
  · simp [chosenGeneratorField,hi,mul_ite,hc,b,chosenPowerChart,MvPowerSeries.pderiv_C,
      MvPowerSeries.pderiv_X,Pi.single_apply,Derivation.leibniz,smul_eq_mul]
  · have hd : jetInvariantAt (chosenPowerEll x (φ n) (φ g₂) u i) (φ g₂ / 2)
        (fun j a => chosenFactor (φ n) i * u j (chosenAxis i a)) :=
      (jetAtPoint_spec _ _ _).2
    fin_cases r <;>
      simp [chosenGeneratorField,hi,mul_ite,mul_add,Finset.sum_add_distrib,hf,map_ofNat,hc,
        b,chosenPowerChart,hd.1 l,hd.2.1 l,hd.2.2 l] <;> ring
  · cases s <;> simp [chosenGeneratorField,hi,mul_ite,hc,b,chosenPowerChart,
      MvPowerSeries.pderiv_C,Derivation.leibniz,smul_eq_mul,chosenPowerExp] <;> ring
#print axioms chosenPowerODE
end
end Q484.HeightGrid

