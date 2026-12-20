import Q484.SignedFull.DirectOrbitGridsAt
import Q484.HeightFull.ChosenFixedSampling
import Q484.HeightFull.ChosenStageStop
import Q484.HeightFull.ChosenEmpty
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

open Q484.HeightGrid.Direct
set_option maxHeartbeats 4000000 in
theorem chosenOrbitGeometryAt (row col : J → I)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ)
    (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharZero K] (x : MarkParam I J → K)
    (hΩ : Ω.adjugate.det ≠ 0)
    (geometry : ∀ r : ℕ, 0 < r →
      let d := Fintype.card (MarkWord I J (2*r))
      let w := twistStoppedVector row col 1 Ω B γ 0
      ∃ b₀ : ℕ, 0 < b₀ ∧
        ∀ j : ℕ → ℕ, (∀ᶠ t in atTop, markStopped r d w (cutoff b₀ t) (level b₀ d t) (j t)) →
        let forms := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
          (cutoff b₀ t) (stageError d (level b₀ d t)) (j t)
        let pool := scaledPool b₀ j
        ∀ seq q : ℕ → ℕ, PaperScale seq (fun t => degree b₀ t (j t)) →
          (∀ t, NeZero (seq t ^ (2*r))) → (∀ t, q t ∣ seq t ^ (2*r)) →
          (∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*r)) →
          (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
            ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
              (forms t) (pool t) p (2*r) (stageSize d (level b₀ d t) (j t)) (q t)) →
          MarkStable row col 1 1 r w (cutoff b₀) j (level b₀ d) ∧
          ∀ (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ),
            ChosenOrbitSequenceAt row col r f a p x seq) :
    HasMarkedGrids Ω.adjugate (projectMarks x) := by
  by_cases h : Nonempty (MarkParam I J)
  · letI := h
    apply chosenOrbitGridsAt row col Ω B γ p x hΩ
    intro U f hf hz a ha r hr c Φ read d w
    obtain ⟨b₀,hb,produce⟩ := geometry r hr
    have hw : w .scalar ≠ 0 := by
      simpa only [w,twistStoppedVector,markNormalized] using hΩ
    obtain ⟨j,growth,prev,stop⟩ := chosenStageStop r d rfl w hw b₀ hb
    obtain ⟨seq,q,scale,nz,hq,hd,sample⟩ := chosenFixedSampling hr hb (Fact.out : p.Prime) w hw j stop
    obtain ⟨stable,data⟩ := produce j stop seq q scale nz hq hd sample
    exact ⟨b₀,hb,j,growth,prev,stable,seq,q,_,_,sample,data f a⟩
  · refine cm_grids_of_residuals row col 1 1 Ω.adjugate
      (fun i => (twistV Ω B i 0,twistV Ω B i 1)) (-γ) (projectMarks x) one_ne_zero hΩ ?_
    intro f _ hz a ha
    exfalso
    apply ha
    let k := aeval (fun i => (a i : ℚ)) f
    have eq (L : Type) [Field L] [CharZero L] (y : MarkIndex I J → L) :
        algebraMap ℚ L k = aeval y f := by
      change ((Algebra.ofId ℚ L).comp (aeval (fun i => (a i : ℚ)))) f = _
      congr 1
      ext i
      exact (h ⟨.inl i⟩).elim
    have hk : k = 0 := (map_eq_zero_iff (algebraMap ℚ K)
      (algebraMap ℚ K).injective).mp ((eq _ (projectMarks x)).trans hz)
    rw [← eq, hk, map_zero]

#print axioms chosenOrbitGeometryAt
end Q484.Height


