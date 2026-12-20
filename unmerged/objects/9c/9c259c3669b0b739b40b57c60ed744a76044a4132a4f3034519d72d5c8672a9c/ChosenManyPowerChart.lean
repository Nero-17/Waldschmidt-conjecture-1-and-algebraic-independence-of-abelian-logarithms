import Q484.HeightFull.ChosenPowerODE
import Q484.SignedFull.DirectPsiManyGeneratorCosts
namespace Q484.HeightGrid
open MvPowerSeries Q484.Crystal Q484.CrystalFull Q484.Signed.Direct
noncomputable section
variable {I J K : Type} [NormedField K] [CharZero K] {d : ℕ}
    (x : ChosenGenerator I J → K) (n : K) (g₂ : PsiAxis I → K) (u : Fin d → Col I J → K)
def chosenManyPowerChart : ChosenGenerator I J → MvPowerSeries (Fin d) K
  | .inl _ => C (x (.inl ())) + ∑ j, C (u j .scalar) * X j
  | .inr (.inl (i,r)) => chosenPowerEll x n (g₂ i) u i (![2,0,1] r)
  | .inr (.inr (j,b)) => C (x (.inr (.inr (j,b)))) *
      finalJetExp (fun l => (if b then -n else n) * u l (.center j))

theorem chosenManyPowerChart_origin (a : ChosenGenerator I J) :
    constantCoeff (chosenManyPowerChart x n g₂ u a) = x a := by
  rcases a with ⟨⟩ | (⟨i,r⟩|⟨j,b⟩)
  · simp [chosenManyPowerChart]
  · fin_cases r <;> simp [chosenManyPowerChart,chosenPowerEll,(jetAtPoint_spec _ _ _).1]
  · simp [chosenManyPowerChart,← coeff_zero_eq_constantCoeff,finalJetExp_coeff]
#print axioms chosenManyPowerChart_origin
end
end Q484.HeightGrid

namespace Q484.HeightGrid
open Q484.Crystal Q484.CrystalFull Q484.Signed.Direct MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I J F K : Type} [Field F] [NormedField K] [CharZero K] {d : ℕ}
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem chosenManyPowerODE (φ : F →+* K) (x : ChosenGenerator I J → K) (n : F) (g₂ : PsiAxis I → F)
    (u : Fin d → Col I J → K) (l : Fin d) (a : ChosenGenerator I J) :
    let b := chosenManyPowerChart x (φ n) (φ ∘ g₂) u
    aeval b (∑ t, C (u l t) * MvPolynomial.map φ (chosenManyGeneratorField n g₂ t a)) =
      MvPowerSeries.pderiv l (b a) := by
  intro b
  have hf (i : I ⊕ (Fin 2 ⊕ Fin 2)) : φ (chosenFactor n i) = chosenFactor (φ n) i := by
    cases i <;> simp [chosenFactor]
  have hi (p : Prop) [Decidable p] (a : MvPolynomial (ChosenGenerator I J) F) :
      aeval b (MvPolynomial.map φ (if p then a else 0)) =
      if p then aeval b (MvPolynomial.map φ a) else 0 := by split <;> simp
  have hc (a : K) : algebraMap K (MvPowerSeries (Fin d) K) a = MvPowerSeries.C a := rfl
  rcases a with ⟨⟩ | (⟨i,r⟩|⟨j,s⟩)
  · simp [chosenManyGeneratorField,chosenAxisOfGen,Function.comp_apply,chosenGeneratorField,hi,mul_ite,hc,b,chosenManyPowerChart,MvPowerSeries.pderiv_C,
      MvPowerSeries.pderiv_X,Pi.single_apply,Derivation.leibniz,smul_eq_mul]
  · have hd : jetInvariantAt (chosenPowerEll x (φ n) (φ (g₂ i)) u i) (φ (g₂ i) / 2)
        (fun j a => chosenFactor (φ n) i * u j (chosenAxis i a)) :=
      (jetAtPoint_spec _ _ _).2
    fin_cases r <;>
      simp [chosenManyGeneratorField,chosenAxisOfGen,Function.comp_apply,chosenGeneratorField,hi,mul_ite,mul_add,Finset.sum_add_distrib,hf,map_ofNat,hc,
        b,chosenManyPowerChart,hd.1 l,hd.2.1 l,hd.2.2 l] <;> ring
  · cases s <;> simp [chosenManyGeneratorField,chosenAxisOfGen,Function.comp_apply,chosenGeneratorField,hi,mul_ite,hc,b,chosenManyPowerChart,
      MvPowerSeries.pderiv_C,Derivation.leibniz,smul_eq_mul,chosenPowerExp] <;> ring
#print axioms chosenManyPowerODE
end
end Q484.HeightGrid


