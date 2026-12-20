import Q484.JointCrystal.ManyActualEntryDescent
import Q484.Crystal.Columns

namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull MvPowerSeries
noncomputable section
variable {I J : Type} [DecidableEq (Col I J)] {n : ℕ}

def finalJetFixedAxis (F : Type) [Field F] (re : Fin n ≃ Col I J)
    (j : Fin 2) (t : Fin n) (a : Fin 2) : F :=
  (Pi.single (re t) 1 : Col I J → F) (.fixed a j)

theorem finalJetFixedAxis_map {F K : Type} [Field F] [Field K] (φ : F →+* K)
    (re : Fin n ≃ Col I J) :
    (fun j t => φ ∘ finalJetFixedAxis F re j t) = finalJetFixedAxis K re := by
  funext j t a
  by_cases h : Col.fixed a j = re t <;> simp [finalJetFixedAxis, Pi.single_apply, h]

variable {F K : Type} [NormedField F] [CharZero F] [NormedField K] [CharZero K]

def finalJetFixedFamily (re : Fin n ≃ Col I J) (z : Fin 2 × Fin 3 → F) (c : Fin 2 → F) :=
  jetPointFamily z c (finalJetFixedAxis F re)

theorem finalJetFixedFamily_map (φ : F →+* K) (re : Fin n ≃ Col I J)
    (z : Fin 2 × Fin 3 → F) (c : Fin 2 → F) :
    MvPowerSeries.map φ ∘ finalJetFixedFamily re z c =
      finalJetFixedFamily re (φ ∘ z) (φ ∘ c) := by
  unfold finalJetFixedFamily
  rw [← finalJetFixedAxis_map φ re]
  funext p
  obtain ⟨j,k⟩ := p
  exact congrFun (manyJetPoint_map φ (fun i => z (j,i)) (c j) (finalJetFixedAxis F re j)) k

theorem finalJetFixedFamily_coeff_map (φ : F →+* K) (re : Fin n ≃ Col I J)
    (z : Fin 2 × Fin 3 → F) (c : Fin 2 → F) (d : Fin n →₀ ℕ)
    (f : MvPolynomial (Fin 2 × Fin 3) F) :
    φ (coeff d (MvPolynomial.aeval (finalJetFixedFamily re z c) f)) =
      coeff d (MvPolynomial.aeval (finalJetFixedFamily re (φ ∘ z) (φ ∘ c))
        (MvPolynomial.map φ f)) := by
  simpa only [finalJetFixedFamily, finalJetFixedAxis_map] using
    manyJetCoefficient_map φ z c (finalJetFixedAxis F re) d f

#print axioms finalJetFixedFamily_map
#print axioms finalJetFixedFamily_coeff_map
end
end Q484.Signed.Direct

