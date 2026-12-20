import Q484.Katz.Entry77ReceiveAll
import Q484.Katz.Entry77CutField
import Q484.Katz.Entry77CutUniform
import Q484.Katz.Entry77AtFrames
namespace Q484.Katz
open Q484.CrystalFull Q484.Crystal Q484.Readout Matrix
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

theorem Entry77Frames.receive {σ F K S : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [Algebra F K] [Fintype σ]
    {D : S → Type} [∀ v, NormedField (D v)] [∀ v, CompleteSpace (D v)]
    {E₀ E : WeierstrassCurve F} {N : ℝ} {B : Matrix (Fin 2) (Fin 2) K}
    (frames : Entry77Frames (σ:=σ) N E₀ (fun _ : Unit => E) (fun _ => B))
    (hn : 0 ≤ N) (hb : B.det = 1)
    (emb : ∀ v, F →+* D v) (lift : ∀ v, D v →+* K) (iso : ∀ v x, ‖lift v x‖ = ‖x‖)
    (compat : ∀ v a, lift v (emb v a) = algebraMap F K a) :
    ∃ (T : ∀ v, Matrix (Fin 2) (Fin 2) (D v)) (A : ℕ → Matrix (Fin 2) (Fin 2) F) (C : ℝ),
      (∀ v, (T v).map (lift v) = B) ∧ 0 < C ∧
      ∀ P M : ℝ, 0 ≤ P → 0 ≤ M → ∀ n : ℕ, ⌈C*(1+P+M)⌉₊ ≤ n →
      (∀ i j, ‖B⁻¹ i j - algebraMap F K (A (n+1) i j)‖ ≤ (2:ℝ)^(-40*P-M)) ∧
      ∀ (I J : Type) (k : ℕ) (w : Fin k → Col I J),
        ‖pureCoordinates k (Q484.JointCrystal.jetDirection I J K) w -
          pureCoordinates k (entry77PureCut I J B ((A (n+1)).map (algebraMap F K))) w‖ ≤
            (2:ℝ)^(-40*P-M) := by
  obtain ⟨u,_,ρ,hu,hr,_,_,_,each⟩ := frames
  obtain ⟨_,_,_,h,_,jet,e,_,es,eq⟩ := each ()
  obtain ⟨a,_,ode,_,_,conv,C,hC,cut⟩ := entry77CutUniform jet u hu hr e es B eq hn hb
  obtain ⟨T,A,hT,hA,_⟩ := entry77ReceiveAll (algebraMap F K) emb lift iso compat B hb
    (fun n => Matrix.of (entry77Cut a.L (algebraMap F K u) n)) (entry77CutField (h:=h) a ode) conv
  refine ⟨T,A,C,hT,hC,?_⟩
  intro P M hp hm n order
  obtain ⟨matrix,coord⟩ := cut P M hp hm n order
  constructor
  · intro i j
    change ‖B⁻¹ i j - ((A (n+1)).map (algebraMap F K)) i j‖ ≤ _
    rw [hA]
    exact matrix i j
  · rw [hA]
    exact coord
#print axioms Entry77Frames.receive
end Q484.Katz
