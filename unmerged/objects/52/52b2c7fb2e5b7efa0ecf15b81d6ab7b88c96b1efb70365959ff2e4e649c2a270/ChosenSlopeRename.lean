import Q484.HeightFull.ChosenShiftTotal
import Q484.SignedFull.DirectPsiH
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.CrystalFull Q484.HeightDisk MvPolynomial
noncomputable section
variable {F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency true

def slopeAxis : Fin 3 → ChosenGenerator Unit Empty := directPsiAxis ()

theorem slopeRename (g₂ : F) (p : MvPolynomial (Fin 3) F) :
    rename slopeAxis (hjetField (psiHZ g₂) 0 p) = directPsiDz g₂ () (rename slopeAxis p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [show hjetField (psiHZ g₂) 0 (C a) = 0 from Derivation.map_algebraMap _ a,
      map_zero,rename_C]; symm; exact (directPsiDz (J:=Empty) g₂ ()).map_algebraMap a
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a i ha =>
    have hi : rename slopeAxis (hjetField (psiHZ g₂) 0 (X i)) =
        directPsiDz g₂ () (rename slopeAxis (X i)) := by
      rw [hjetField_X]
      fin_cases i <;> simp [slopeAxis,directPsiDz,directPsiAxis,psiHZ,pderiv_X,smul_eq_mul,map_ofNat]
    rw [Derivation.leibniz,map_mul (rename slopeAxis) a,Derivation.leibniz]
    simp only [smul_eq_mul,map_add,map_mul,ha,hi]

def slopeEval (σ : F →+* K) (w : Fin 3 → MvPowerSeries (Fin d) K) :=
  eval₂Hom (MvPowerSeries.C.comp σ) (fun a : ChosenGenerator Unit Empty => match a with
    | .inr (.inl (_,r)) => w r
    | _ => 0)

theorem slopeEval_X (σ : F →+* K) (w : Fin 3 → MvPowerSeries (Fin d) K) (i : Fin 3) :
    slopeEval σ w (X (slopeAxis i)) = w i := by simp [slopeEval,slopeAxis,directPsiAxis]

theorem slopeEval_iter (σ : F →+* K) (g₂ : F) (w : Fin 3 → MvPowerSeries (Fin d) K) (m : ℕ) :
    slopeEval σ w (directPsiDeriv g₂ () 0 (m+1)) =
      eval₂Hom (MvPowerSeries.C.comp σ) w ((hjetField (psiHZ g₂) 0)^[m] (X 1)) := by
  have he : (slopeEval σ w).comp (rename slopeAxis).toRingHom =
      eval₂Hom (MvPowerSeries.C.comp σ) w := by
    ext a
    · simp [slopeEval]
    · simp [slopeEval_X]
  rw [← he,RingHom.comp_apply]
  change _ = slopeEval σ w (rename slopeAxis _)
  apply congrArg
  unfold directPsiDeriv
  induction m with
  | zero => simp [directPsiDz,directPsiAxis,slopeAxis,pderiv_X,smul_eq_mul]
  | succ m ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (hjetField _ _),slopeRename,ih]

#print axioms slopeEval_iter
end
end Q484.Signed.Direct
