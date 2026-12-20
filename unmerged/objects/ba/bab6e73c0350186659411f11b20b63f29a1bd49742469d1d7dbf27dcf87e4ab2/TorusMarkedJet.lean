import Q484.MixedFull.TorusJet
import Q484.Mixed.ComplexCharacter

namespace Q484.Mixed
open Q484.FourierCut
variable {F T : Type} [Field F] [Fintype T] {d : ℕ}

noncomputable def markedTorusWeight (a : T → ℤ) (b : T → ℂ)
    (s : (Fin d → ℂ) →L[ℂ] ℂ) (u : T → (Fin d → ℂ) →L[ℂ] ℂ) :
    (Fin d → ℂ) →L[ℂ] ℂ :=
  (∑ t, (a t : ℂ) • u t) - (∑ t, (a t : ℂ) * b t) • s

theorem markedTorusWeight_exp (a : T → ℤ) (b : T → ℂ)
    (s : (Fin d → ℂ) →L[ℂ] ℂ) (u : T → (Fin d → ℂ) →L[ℂ] ℂ)
    (z : Fin d → ℂ) :
    complexCharacter a b (s z) (fun t => Complex.exp (u t z)) =
      1 * Complex.exp (markedTorusWeight a b s u z) := by
  simp only [complexCharacter, markedTorusWeight, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, one_mul]
  rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_sum, neg_mul, mul_comm (s z)]
  simp only [Complex.exp_int_mul]

theorem markedTorusJet_holo (τ : F →+* ℂ) (y : T → Fˣ) (a : T → ℤ)
    (w : Fin d → F) (v : Fin d → Fin d → ℂ) (b : T → ℂ)
    (s : (Fin d → ℂ) →L[ℂ] ℂ) (u : T → (Fin d → ℂ) →L[ℂ] ℂ) (x : Fin d → ℂ)
    (hy : ∀ t, τ (y t : F) = Complex.exp (u t x - s x * b t))
    (hw : ∀ i, τ (w i) = markedTorusWeight a b s u (v i)) (k : Fin d → ℕ) :
    τ (torusJet y a w k) =
      holoMultiDeriv v k (fun z => complexCharacter a b (s z)
        (fun t => Complex.exp (u t z))) x / ∏ i, ((k i).factorial : ℂ) := by
  simp_rw [markedTorusWeight_exp]
  refine torusJet_holo τ y a w v 1 _ x ?_ hw k
  simp only [hy, ← Complex.exp_int_mul, ← Complex.exp_sum, one_mul]
  simp only [markedTorusWeight, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 2
  exact Finset.sum_congr rfl fun t _ => by ring

end Q484.Mixed
