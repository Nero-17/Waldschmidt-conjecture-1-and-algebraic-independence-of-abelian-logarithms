import Q484.Katz.Entry77FramesPlaces
import Q484.Katz.Entry77CutAll
namespace Q484.Katz
open Q484.Division NumberField IsDedekindDomain
open Q484.CrystalFull Q484.Crystal Q484.Readout Matrix
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

theorem Entry77Frames.allPlaces {σ F K : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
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
      (∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, let den := d^n * (n.factorial*d^n*1)
        0 < den ∧ Real.log den ≤ n * Real.log ((n:ℝ)+2) +
          (Real.log d + Real.log d) * ((n:ℝ)+n) ∧
        ∀ j k, IsIntegral ℤ ((den:F)*A n j k) ∧
          ∀ v : FinitePlace F, v ((den:F)*A n j k) ≤ 1) ∧
      (∃ H : ℝ, 0 ≤ H ∧ ∀ (ψ : F →+* ℂ) (n : ℕ) j k,
        Real.log (max 1 ‖ψ (A n j k)‖) ≤ H*n) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, ∀ j k,
        ‖B⁻¹ j k - algebraMap F K (A n j k)‖ ≤ δ) ∧
      0 < C ∧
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
  obtain ⟨u,_,ρ,hu,hr,_,_,_,each⟩ := frames
  obtain ⟨_,_,_,h,_,jet,e,_,es,eq⟩ := each ()
  obtain ⟨a,_,ode,_,_,Z,d,hd,hm,den,arch,conv,C,hC,cut⟩ :=
    entry77CutAll jet u hu hr e es B eq hn hb
  have existsT (v) := entry77ReceiveDescent (lift v) (iso v) B hb
    (fun n => (Z n).map (algebraMap F K))
    (fun n i j => ⟨algebraMap L _ (algebraMap F L (Z n i j)),compat v _⟩) conv
  choose T hT using existsT
  exact ⟨T,Z,C,hT,⟨d,hd,den⟩,arch,conv,hC,cut⟩

#print axioms Entry77Frames.allPlaces
end Q484.Katz
