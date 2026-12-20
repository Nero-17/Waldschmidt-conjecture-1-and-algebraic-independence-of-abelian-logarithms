import Q484.SignedFull.DirectOrbitGeometryAt
import Q484.SignedFull.DirectOrbitExpandedAt
import Q484.HeightFull.StoppedUpper
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

open Q484.HeightGrid.Direct Q484.Smooth Q484.Compression Q484.Division IsDedekindDomain NumberField Asymptotics
open Q484.Upper Q484.Corners Q484.General Q484.TraceFull Q484.ExtensionsFull
open Q484.MovingCompare Q484.TraceNext Q484.CompareFull Q484.Quant Q484.ReceivingFull
set_option maxHeartbeats 4000000 in
theorem directPsiOrbitGrids (row col : J → I)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ)
    (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharZero K] (x : MarkParam I J → K)
    {Base : Type} [Field Base] [NumberField Base]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (hΩ : Ω.adjugate.det ≠ 0)
    (geometry : ∀ r : ℕ, 0 < r →
      let d := Fintype.card (MarkWord I J (2*r))
      let w := twistStoppedVector row col 1 Ω B γ 0
      ∃ b₀ : ℕ, 0 < b₀ ∧
        ∀ j : ℕ → ℕ, (∀ᶠ t in atTop, markStopped r d w (cutoff b₀ t) (level b₀ d t) (j t)) →
        let forms := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
          (cutoff b₀ t) (stageError d (level b₀ d t)) (j t)
        let pool := scaledPool b₀ j
        ∃ seq q : ℕ → ℕ, PaperScale seq (fun t => degree b₀ t (j t)) ∧
          (∀ t, NeZero (seq t ^ (2*r))) ∧ (∀ t, q t ∣ seq t ^ (2*r)) ∧
          (∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*r)) ∧
          (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
            ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
              (forms t) (pool t) p (2*r) (stageSize d (level b₀ d t) (j t)) (q t)) ∧
          StoppedOrbit row col 1 1 r w (cutoff b₀) j (level b₀ d) ∧
          ∃ (d₀ eF C : ℕ) (BF cM cA E b α α₁ : ℝ) (initial : ℕ → ℝ),
            0 < d₀ ∧ 0 < exponent d₀ (2*r) ∧
            (∀ c : ℝ, initial =o[atTop] (fun i => (auxU (2*r) (seq i):ℝ)^(-c))) ∧
            0 < α ∧ α/2 ≤ 2*exponent d₀ (2*r) ∧ 0 ≤ b ∧ cA+2 ≤ b ∧ cA+1 ≤ E ∧
            max ((C+131:ℕ):ℝ) 0 + 4 ≤ E ∧ α < α₁ ∧
              ∀ f : MvPolynomial (MarkIndex I J) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
              ∀ a : MarkIndex I J → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 →
                ∀ᶠ i in atTop, ChosenOrbitDataAt row col r f a (2*r) d₀ eF 3 BF
                  ((C+131:ℕ):ℝ) cM cA E b α₁ p place L x (seq i) (degree b₀ i (j i)) (initial i)) :
    ∃ U, HasMarkedGrids U (projectMarks x) := by
  refine ⟨Ω.adjugate, ?_⟩
  by_cases h : Nonempty (MarkParam I J)
  · letI := h
    apply chosenOrbitGridsAt row col Ω B γ p x hΩ
    intro U f hf hz a ha r hr c Φ read d w
    obtain ⟨b₀,hb,produce⟩ := geometry r hr
    have hw : w .scalar ≠ 0 := by
      simpa only [w,twistStoppedVector,markNormalized] using hΩ
    obtain ⟨j,growth,prev,stop⟩ := chosenStageStop r d rfl w hw b₀ hb
    obtain ⟨seq,q,scale,_nz,_hq,_hd,sample,orbit,d₀,eF,C,BF,cM,cA,E,b,α,α₁,initial,hd,
      hpositive,hinitial,ha',he,hb',hbA,hcE,hwE,hα₁,data⟩ := produce j stop
    refine ⟨b₀,hb,j,growth,prev,orbit.stable one_ne_zero,seq,q,_,_,sample,?_⟩
    exact ChosenOrbitSequenceAt.mk (L:=L) scale (by omega : 2 ≤ 2*r) hd hpositive initial
      hinitial eF 3 BF ((C+131:ℕ):ℝ) cM ha' he hb' cA E hbA hcE hwE place hα₁ (data f hf hz a ha)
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

#print axioms directPsiOrbitGrids
end Q484.Height

