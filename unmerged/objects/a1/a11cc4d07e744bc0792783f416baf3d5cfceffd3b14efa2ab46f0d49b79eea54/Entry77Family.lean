import Q484.Katz.Entry76Window
import Q484.JointCrystal.KernelIdeal

namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.Height Q484.Criterion Q484.Readout MvPolynomial
variable {F K : Type} [Field F] [Field K] [CharZero F] [CharZero K]
    [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]

/-- Restrict the joint kernel to the four comparison entries before
passing to the fixed-trace Frobenius orbit. -/
theorem entry77_kernel {ι : Type} {m : ι → K} {B : Matrix (Fin 2) (Fin 2) K}
    (hb : B.det = 1) (tests : integerTests m B)
    (p : MvPolynomial (Fin 2 × Fin 2) F) :
    aeval (fun ij => B ij.1 ij.2) p = 0 ↔
      X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  let i : Fin 2 × Fin 2 → ι ⊕ (Fin 2 × Fin 2) := Sum.inr
  let r : ι ⊕ (Fin 2 × Fin 2) → Fin 2 × Fin 2 := Sum.elim (fun _ => (0,0)) id
  have h : aeval (markedEntries m B) (rename i p) = aeval (fun ij => B ij.1 ij.2) p := by
    rw [aeval_rename]
    rfl
  rw [← h,kernel_principal hb tests]
  constructor
  · intro hp
    have mapped := map_dvd (rename r) hp
    rw [rename_rename,show r ∘ i = id from rfl,rename_id_apply] at mapped
    simpa only [detRelation,map_mul,map_sub,map_one,rename_X] using mapped
  · intro hp
    simpa only [detRelation,map_mul,map_sub,map_one,rename_X] using map_dvd (rename i) hp

theorem entry77_family {I : Type} [LinearOrder I] [Fintype I] [Finite (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (e₀ : ℤ) (m : MarkIndex I (PairIndex I) → K)
    (B : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1)
    (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (mark : MarkIndex I (PairIndex I) → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveStationWindow e₀ m B U (rawFrame U D mark))
    (p : MvPolynomial (Fin 2 × Fin 2) F) :
    aeval (fun ij => B ij.1 ij.2) p = 0 ↔
      X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  have phys := CurveTestWindow.physical e₀ _ _ U (U * D) _ (by rw [Matrix.det_mul,hd,mul_one])
    hu (curve_rawFrame_pure U D mark) (data.orbit.toTests planes)
  exact entry77_kernel hb (integerTests_by_degree _ B U hb hu phys) p

#print axioms entry77_kernel
#print axioms entry77_family
end Q484.Katz
