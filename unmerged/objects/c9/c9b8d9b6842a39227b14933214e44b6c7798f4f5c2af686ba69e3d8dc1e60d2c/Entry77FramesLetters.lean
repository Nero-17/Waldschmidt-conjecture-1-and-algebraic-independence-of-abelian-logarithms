import Q484.Katz.Entry77FramesPlaces
import Q484.Katz.Entry77FullWords
import Q484.Katz.Entry77MarkedLift
import Q484.Katz.Entry77FramesReceive
namespace Q484.Katz
open Q484.Division NumberField IsDedekindDomain
open Q484.CrystalFull Q484.Crystal Q484.Readout Matrix
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

open Q484.JointCrystal Q484.Criterion Q484.HeightGrid MvPolynomial
theorem Entry77Frames.letters {σ F K : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [Algebra F K] [Fintype σ]
    [IsAlgClosed K] (L : Type) [Field L] [NumberField L] [Algebra F L] (p : ℕ) [hp : Fact p.Prime]
    {E₀ E : WeierstrassCurve F} {N : ℝ} {B : Matrix (Fin 2) (Fin 2) K}
    (frames : Entry77Frames (σ:=σ) N E₀ (fun _ : Unit => E) (fun _ => B))
    (hn : 0 ≤ N) (hb : B.det = 1)
    (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    letI := markedPlace_isMaximal (algebraMap F K) hp.out hπ
    letI := markedPlace_liesOver (algebraMap F K) hp.out hπ
    let D := receiveField L p (markedPlace (algebraMap F K))
    ∃ pt : ∀ v, MarkParam (Fin 2) Empty → D v,
    ∀ {I J X Ξ T : Type} [Fintype (Col I J)] [DecidableEq (Col I J)] [IsEmpty I] [IsEmpty J]
      (q : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) {m : ℕ} (y : Node I J m)
      (s : Finset T) (c : Ξ → X → X → T → L)
      (words : Ξ → X → X → T → List (Fin (2 * degreeBound q) → Col I J))
      (localM scale : ℝ),
    (∀ v z i j t, t ∈ s → ‖algebraMap L (D v) (c z i j t)‖ ≤ (2:ℝ)^localM) →
    Entry77FiniteWords (L:=D) (fun v => algebraMap L (D v)) pt
      (fun z => Matrix.of fun i j => entry77Expand s (c z i j) (words z i j)
        (pureCoordinates _ (Q484.JointCrystal.jetDirection I J L)))
      (fun _ z => Matrix.of fun i j => entry77Expand s (MvPolynomial.C ∘ c z i j) (words z i j)
        (fun w => MvPolynomial.map (algebraMap ℚ L) (entry77FullPoly entry77Idx q
          (fiveShears (fun i => ((y (.inr i)).val : ℚ))) w)))
      localM scale (receivingJet q 0 B 0 0 y = pureCoordinates _ (Q484.JointCrystal.jetDirection I J K)) := by
  letI := markedPlace_isMaximal (algebraMap F K) hp.out hπ
  letI := markedPlace_liesOver (algebraMap F K) hp.out hπ
  obtain ⟨lift,iso,_,T,_,_,hT,_⟩ := frames.places L p hn hb hπ
  refine ⟨fun v => entry77Pt (T v),?_⟩
  intro I J X Ξ t fi de ei ej q m y s c words localM scale bound
  exact entry77FullWords (fun v => algebraMap L _) lift iso T B hT hb q y _ _ s
    (fun _ => c) (fun _ => words) localM scale bound
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
#print axioms Entry77Frames.letters
end Q484.Katz
