import Q484.Katz.Entry77FramesPlaces
import Q484.Katz.Entry77LiftReceiving
import Q484.Katz.Entry77MarkedLift
import Q484.Katz.Entry77FramesReceive
namespace Q484.Katz
open Q484.Division NumberField IsDedekindDomain
open Q484.CrystalFull Q484.Crystal Q484.Readout Matrix
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

open Q484.JointCrystal Q484.Criterion Q484.HeightGrid MvPolynomial
theorem Entry77Frames.jetAtPlaces {σ F K : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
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
      (∀ v, (T v).map (lift v) = B) ∧
      (∀ {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)] [IsEmpty I] [IsEmpty J]
        (q : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) {m : ℕ} (y : Node I J m)
        (v) (w : Fin (2 * degreeBound q) → Col I J),
        lift v (MvPolynomial.eval (entry77Pt (T v)) (MvPolynomial.map (algebraMap L (D v))
          (MvPolynomial.map (algebraMap ℚ L) (entry77FullPoly entry77Idx q
            (fiveShears (fun i => ((y (.inr i)).val : ℚ))) w)))) = receivingJet q 0 B 0 0 y w) ∧
      0 < C ∧
      ∀ P M : ℝ, 0 ≤ P → 0 ≤ M → ∀ n : ℕ, ⌈C*(1+P+M)⌉₊ ≤ n →
      (∀ i j, ‖B⁻¹ i j - algebraMap F K (A (n+1) i j)‖ ≤ (2:ℝ)^(-40*P-M)) ∧
      ∀ (I J : Type) (k : ℕ) (w : Fin k → Col I J),
        ‖pureCoordinates k (Q484.JointCrystal.jetDirection I J K) w -
          pureCoordinates k (entry77PureCut I J B ((A (n+1)).map (algebraMap F K))) w‖ ≤
            (2:ℝ)^(-40*P-M) := by
  letI := markedPlace_isMaximal (algebraMap F K) hp.out hπ
  letI := markedPlace_liesOver (algebraMap F K) hp.out hπ
  obtain ⟨lift,iso,compat,T,A,C,hT,hC,cut⟩ := frames.places L p hn hb hπ
  refine ⟨lift,iso,compat,T,A,C,hT,?_,hC,cut⟩
  intro I J fi de ei ej q m y v w
  exact entry77LiftReceiving (algebraMap L _) (lift v) (T v) B (hT v) hb q y w
#print axioms Entry77Frames.jetAtPlaces
end Q484.Katz
