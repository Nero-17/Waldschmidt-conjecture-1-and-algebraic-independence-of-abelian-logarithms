import Q484.CrystalFull.JetManyFrames
import Q484.CrystalFull.JetShiftDet

namespace Q484.CrystalFull
open Matrix
variable {σ F K R : Type*} [CommRing R] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [Fintype σ]

theorem JetManyFrames.det {φ : F →+* K} {A B : Polynomial F} {h : (A^3-27*B^2).eval 0 ≠ 0}
    {i : R →+* K} {ρ N : ℝ} {U : F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K}
    (frames : JetManyFrames (σ:=σ) φ A B h i ρ N U) (hN : 0 ≤ N)
    {u : F} (hu : ‖φ u‖ < ρ) {e : PowerSeries R →+* K}
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) :
    (U u e).det = 1 := by
  unfold JetManyFrames at frames
  obtain ⟨_,_,H⟩ := frames
  obtain ⟨a,_,ha,_,hl,_,_⟩ := H u hu e es (fun _ _ => 0) (fun _ _ => by simpa using hN)
  have hd := congrArg Matrix.det a.inverse
  rw [det_mul,jetShiftDet _ a.L a.conv hl a.init,one_mul,det_one] at hd
  rw [← ha]
  exact hd

#print axioms JetManyFrames.det
end Q484.CrystalFull
