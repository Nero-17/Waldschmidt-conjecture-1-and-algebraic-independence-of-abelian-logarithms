import Q484.Katz.Entry77MarkedLift
import Q484.Katz.Entry77FramesReceive
namespace Q484.Katz
open Q484.Division NumberField IsDedekindDomain
open Q484.CrystalFull Q484.Crystal Q484.Readout Matrix
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

theorem Entry77Frames.places {σ F K : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [Algebra F K] [Fintype σ]
    [IsAlgClosed K] (L : Type) [Field L] [NumberField L] [Algebra F L] (p : ℕ) [hp : Fact p.Prime]
    {E₀ E : WeierstrassCurve F} {N : ℝ} {B : Matrix (Fin 2) (Fin 2) K}
    (frames : Entry77Frames (σ:=σ) N E₀ (fun _ : Unit => E) (fun _ => B))
    (hn : 0 ≤ N) (hb : B.det = 1)
    (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    letI := markedPlace_isMaximal (algebraMap F K) hp.out hπ
    letI := markedPlace_liesOver (algebraMap F K) hp.out hπ
    let D := receiveField L p (markedPlace (algebraMap F K))
    ∃ (lift : ∀ v, D v →+* K),
      (∀ v x, ‖lift v x‖ = ‖x‖) ∧
      (∀ v a, lift v (algebraMap L _ (algebraMap F L a)) = algebraMap F K a) ∧
    ∃ (T : ∀ v, Matrix (Fin 2) (Fin 2) (D v)) (A : ℕ → Matrix (Fin 2) (Fin 2) F) (C : ℝ),
      (∀ v, (T v).map (lift v) = B) ∧ 0 < C ∧
      ∀ P M : ℝ, 0 ≤ P → 0 ≤ M → ∀ n : ℕ, ⌈C*(1+P+M)⌉₊ ≤ n →
      (∀ i j, ‖B⁻¹ i j - algebraMap F K (A (n+1) i j)‖ ≤ (2:ℝ)^(-40*P-M)) ∧
      ∀ (I J : Type) (k : ℕ) (w : Fin k → Col I J),
        ‖pureCoordinates k (Q484.JointCrystal.jetDirection I J K) w -
          pureCoordinates k (entry77PureCut I J B ((A (n+1)).map (algebraMap F K))) w‖ ≤
            (2:ℝ)^(-40*P-M) := by
  letI := markedPlace_isMaximal (algebraMap F K) hp.out hπ
  letI := markedPlace_liesOver (algebraMap F K) hp.out hπ
  obtain ⟨lift,iso,compat⟩ := entry77MarkedLift L p (algebraMap F K) hπ
  refine ⟨lift,iso,compat,?_⟩
  exact frames.receive hn hb
    (fun v => (algebraMap L (receiveField L p (markedPlace (algebraMap F K)) v)).comp
      (algebraMap F L)) lift iso compat
#print axioms Entry77Frames.places
end Q484.Katz
