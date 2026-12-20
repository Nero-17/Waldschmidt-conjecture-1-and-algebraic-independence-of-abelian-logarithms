import Q484.HeightFull.ChosenGridSlots
import Q484.HeightFull.ChosenStage
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 1600000 in
theorem chosenStopScale (row col : J → I) (r : ℕ)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ)
    (hU : Ω.adjugate.det ≠ 0)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (Φ : MarkPower I J r →L[ℂ] ℂ) (ha : aeval (fun j => (a j : ℂ)) f ≠ 0)
    (read : ∀ z, Φ (markedSample r Ω.adjugate z) = Ω.adjugate.det ^ r * aeval z f)
    (u v b₀ : ℕ) (j seq q : ℕ → ℕ) (p : ℕ)
    (forms : ℕ → Set ((Fin (2*r) → Col I J) → ℤ)) (pool : ℕ → Finset ℕ) :
          let d := Fintype.card (MarkWord I J (2*r))
          let w := twistStoppedVector row col 1 Ω B γ 0
            let W := fun l => markedStage r w (cutoff b₀ l) (stageError d (level b₀ d l)) (j l)
            let scale := fun l => stageSize d (level b₀ d l) (j l)
            Tendsto scale atTop atTop →
            (∀ᶠ l in atTop, ∀ i < j l,
              cutoff b₀ l i ≤ ((2^((stageSize d (level b₀ d l) (j l))^4) : ℕ) : ℤ) ∧
              stageError d (level b₀ d l) i ≤ ((2:ℝ)^(2*(stageSize d (level b₀ d l) (j l))^5))⁻¹) →
            MarkStable row col 1 1 r w (cutoff b₀) j (level b₀ d) →
              (∀ᶠ l in atTop, seq l = sampledIndex (forms l) (pool l) (q l) ∧
                ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
                  (forms l) (pool l) p (2*r) (scale l) (q l)) →
            let V := fun i => (twistV Ω B i 0,twistV Ω B i 1)
            ∀ᶠ l in atTop,
              stageCutoff r row col 1 1 Ω.adjugate V (-γ) one_ne_zero hU f a Φ ha read (u+v+1) ≤ scale l ∧
              scale l ≤ seq l ∧ seq l ≤ 2*scale l ∧
              (∀ t D : ℕ, t ≤ seq l ^ u → D ≤ seq l ^ v → t*D+1 ≤ seq l^(u+v+1)) ∧
              (∀ i < j l, cutoff b₀ l i ≤ ((2^((scale l)^4) : ℕ) : ℤ) ∧
                stageError d (level b₀ d l) i ≤ ((2:ℝ)^(2*(scale l)^5))⁻¹) ∧
              W l = markedStage r (markNormalized row col 1 1 Ω.adjugate V (-γ) 0 0)
                (cutoff b₀ l) (stageError d (level b₀ d l)) (j l) ∧
              (∀ u c, ∀ x ∈ W l, tensorAction (2*r) (markMatrix row col 1 1 u c) x ∈ W l) := by
  intro d w W scale growth prev stable sample V
  unfold MarkStable at stable
  simp only [Int.cast_one] at stable
  filter_upwards [growth.eventually (eventually_ge_atTop (stageCutoff r row col 1 1 Ω.adjugate V (-γ)
    one_ne_zero hU f a Φ ha read (u+v+1))),growth.eventually (eventually_ge_atTop 2),prev,stable,sample]
    with l hc hg hp hs hm
  have lo : scale l ≤ seq l := hm.1.symm ▸ hm.2.2.2.2.1
  have hi : seq l ≤ 2*scale l := hm.1.symm ▸ hm.2.2.2.2.2.1
  refine ⟨hc,lo,hi,?_,hp,?_,hs⟩
  · intro t D ht hd
    have h2 := hg.trans lo
    have h := Nat.mul_le_mul ht hd
    rw [← pow_add] at h
    rw [pow_succ]
    have hh := Nat.mul_le_mul_left (seq l ^ (u+v)) h2
    have : 0 < seq l ^ (u+v) := pow_pos (by omega) _
    omega
  · simp only [W,w,V,twistStoppedVector,add_zero]

#print axioms chosenStopScale
end Q484.Height
