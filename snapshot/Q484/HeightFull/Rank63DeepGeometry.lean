import Q484.HeightFull.Rank63FrameChoice
import Q484.HeightFull.Rank63JointCofinal
import Q484.HeightFull.Rank63JointGeometry
import Q484.HeightFull.TwistValue
import Q484.HeightFull.ChosenBernardiJoint
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial Q484.HeightFull Topology Q484.HeightGrid.Direct
open scoped Classical
local instance rankDeepPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]
set_option maxHeartbeats 4200000
set_option maxRecDepth 5000
theorem rank63DeepGeometry
    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [TopologicalSpace (bernardiFibre W p)] [IsTopologicalAddGroup (bernardiFibre W p)]
    [CompactSpace (bernardiFibre W p)] [T2Space (bernardiFibre W p)]
    [TotallyDisconnectedSpace (bernardiFibre W p)]
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (globalLog : ∃ L : bernardiFibre W p →+ ℚ_[p.val], Continuous L ∧
      q = L.comp (bernardiActualPoint W p.val))
    {U : Set (bernardiFibre W p)} {V : Set ℚ_[p.val]}
    (hU : U ∈ 𝓝 0) (hV : V ∈ 𝓝 0)
    {F : Type} [Field F] [CharZero F] {g₂ g₃ : F}
    (f : (W.map (Int.castRingHom ℚ)).Point →+ (markedShort g₂ g₃).Point)
    (inj : Function.Injective f)  
    (R₀ : PowerSeries ℚ_[p.val]) (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (Λ quasi : ℤ × ℤ →+ ℂ) (hΩ : (twistPeriods Λ quasi).det = twistTau)
    (geometry : ∀ m : ℕ, 2 ≤ m →
      (∀ a ∈ AddSubgroup.closure (Set.range P),
        bernardiActualPoint W p.val (m • a) ∈ U ∧ q (m • a) ∈ V) →
      LinearIndependent ℤ (fun i => f (m • P i)) →
      (∀ i, markedX (f (m • P i)) ≠ 0 ∧ markedY (f (m • P i)) ≠ 0) →
      ∃ (z t : I → ℂ) (γ : PairIndex I → ℂ),
      let Ω := twistPeriods Λ quasi
      let B := twistLiftColumns z t
      let row := fun j : PairIndex I => j.val.1
      let col := fun j : PairIndex I => j.val.2
      let x := rank63Frame W p.val R₀ l q P m
      ∀ r : ℕ, 0 < r →
      let d := Fintype.card (MarkWord I (PairIndex I) (2*r))
      let w := twistStoppedVector row col 1 Ω B γ 0
      ∃ b₀ : ℕ, 0 < b₀ ∧
        ∀ j : ℕ → ℕ, (∀ᶠ t in atTop, markStopped r d w (cutoff b₀ t) (level b₀ d t) (j t)) →
        let forms := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r)) (pureCoordinates (2*r) w)
          (cutoff b₀ t) (stageError d (level b₀ d t)) (j t)
        let pool := scaledPool b₀ j
        ∀ seq q : ℕ → ℕ, PaperScale seq (fun t => degree b₀ t (j t)) →
          (∀ t, NeZero (seq t ^ (2*r))) → (∀ t, q t ∣ seq t ^ (2*r)) →
          (∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*r)) →
          (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
            ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I (PairIndex I))) (pureCoordinates (2*r) w)
              (forms t) (pool t) p.val (2*r) (stageSize d (level b₀ d t) (j t)) (q t)) →
          MarkStable row col 1 1 r w (cutoff b₀) j (level b₀ d) ∧
          ∀ (f : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (a : MarkIndex I (PairIndex I) → ℤ),
            ChosenOrbitSequence row col r f a p.val x seq) :
    ∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧ k ∣ m ∧
      rank63Batch (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
        (rank63Frame W p.val R₀ l q P m) := by
  intro k hk
  obtain ⟨m,hm,dv,all⟩ := rank63FrameChoice W p q P free globalLog hU hV f inj k hk
  obtain ⟨small,ind,coords⟩ := all m (by omega) dvd_rfl
  obtain ⟨z,t,γ,run⟩ := geometry m hm small ind coords
  refine ⟨m,by omega,dv,rank63Batch.ofGeometry _ _ (twistPeriods Λ quasi)
    (twistLiftColumns z t) γ p.val _ ?_ run⟩
  rw [twist_det _ hΩ,twistTau]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
#print axioms rank63DeepGeometry
end Q484.Height
