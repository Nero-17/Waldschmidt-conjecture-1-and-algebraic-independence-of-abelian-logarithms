import Q484.SignedFull.SinglePoincarePull33
import Q484.SignedFull.SinglePullSample33
import Q484.SignedFull.SinglePoincareNormalizedV7
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Matrix Q484.CompareFull Q484.Upper Q484.NodeVary Q484.Main Q484.MovingCompare Q484.QuantTheta Q484.Tensor Q484.Smooth
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
open Filter Q484.Scales Q484.Signed
theorem singlePoincarePullNormalized33 {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

    {r d b : ℕ} (hb : 0 < b) (c : (Fin (2*r) → Col I J) → ℚ)
    (row col : J → I) (sign n₀ : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (v₀ : I → ℂ × ℂ) (z₀ : J → ℂ) (seq aux j₀ : ℕ → ℕ) (prime : ℕ)
    (nz : ∀ t, NeZero (seq t ^ (2*r))) (hq₀ : ∀ t, aux t ∣ seq t ^ (2*r))
    (hd₀ : ∀ t, ∀ l : ↥(scaledPool b j₀ t), l.val ∣ seq t ^ (2*r))
    (stop : ∀ᶠ t in atTop, let dim := Fintype.card (MarkWord I J (2*r))
      markStopped r dim (markNormalized row col sign n₀ U v₀ z₀ 0 0) (cutoff b t) (level b dim t) (j₀ t))
    (sample : ∀ᶠ t in atTop, let dim := Fintype.card (MarkWord I J (2*r))
      let h := pureCoordinates (2*r) (markNormalized row col sign n₀ U v₀ z₀ 0 0)
      let forms := singlePullForms28 (2*r) (stageForms (symmetryForms (Col I J) (2*r)) h
        (cutoff b t) (stageError dim (level b dim t)) (j₀ t))
      seq t = sampledIndex forms (scaledPool b j₀ t) (aux t) ∧
      ConditionedAt (fun _ => (Sum.inl () : SingleCol I J)) (selectTensor ℂ (2*r) h) forms
        (scaledPool b j₀ t) prime (2*r) (stageSize dim (level b dim t) (j₀ t)) (aux t)) :
    ∀ᶠ l : ℕ in atTop,
    let dim := Fintype.card (MarkWord I J (2*r))
    let m := seq l
    let j := j₀ l
    let D := degree b l j
    let ε := stageError dim (level b dim l)
    ∀ {L : ℕ} (e : Fin d ≃ SingleCol I J)
    (p : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    {K : Type} [Field K] [CharZero K] (σ : K →ₐ[ℚ] ℂ)
    (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (x : MarkParam I J → Fin L) (ω : ℂ),
    let h := pureCoordinates (2*r) (markNormalized row col sign n₀ U v₀ z₀ 0 0)
    let H := cutoff b l
    let F := stageForms (symmetryForms (Col I J) (2*r)) h H ε j
    equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c) < equationSpace ℚ F →
    (∀ (T : Submodule ℚ ((Fin (2*r) → Fin d) → ℚ)),
      (∀ w ∈ equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c),
        (fun u => w (selectCol ∘ e ∘ u)) ∈ T) →
      ∀ y : MarkParam I J → Fin L, ∀ direction : (Fin (2*r) → Fin d) → ℂ,
        U.det^(2*r) • direction = gridTensor row col r U p a (some y) ∘ (fun u => selectCol ∘ e ∘ u) →
        Metric.infDist (WithLp.toLp 2 ((ω^(2*r)) • direction) : EuclideanSpace ℂ (Fin (2*r) → Fin d))
          (complexSpace T : Set _) ≤ (2:ℝ)^(-((m:ℝ)^4))) →
    2 ≤ Module.finrank ℚ (equationSpace ℚ F) →
    let forms := singlePullForms28 (2*r) F
    let scalar := fun _ : Fin (2*r) => (Sum.inl () : SingleCol I J)
    let pool := scaledPool b j₀ l
    letI := nz l
    letI : ∀ p : ↥pool, Fact p.val.Prime := fun p => ⟨(Finset.mem_filter.mp p.property).2⟩
    let hq := hq₀ l
    let hdiv := hd₀ l
    ∀ (B : ∀ p : ↥pool, Submodule (ZMod p.val) ((Fin (2*r) → SingleCol I J) → ZMod p.val)),
    (∀ p : ↥pool, IsCompl (reducedEquationLattice p.val forms) (B p)) →
    let S := (samplingSubgroup scalar pool hq hdiv B).map
      (permute (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) e) (m^(2*r))).toAddMonoidHom
    S.index = m ∧ ∀ g : (Matrix (Fin d) (Fin d) (ZMod (m^(2*r))))ˣ,
    Four (relabelGroup g S) (D:ℝ) ((2:ℝ)^Scales.count b l j) m
      ((ω^(2*r)) • (fun u : Fin (2*r) → Fin d =>
        tensorAction (2*r) (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)
          (fun w => σ (MvPolynomial.eval (fun t => gridNode K (x t)) (coefficients row col r p a K w)))
          (selectCol ∘ e ∘ u))) := by

  let w := markNormalized row col sign n₀ U v₀ z₀ 0 0
  have same : (w ∘ selectCol) ∘ collapseCol = w := by
    funext i
    cases i <;> rfl
  have hj : ∀ᶠ t in atTop, j₀ t < Fintype.card (MarkWord I J (2*r)) :=
    stop.mono fun _ h => h.1
  filter_upwards [singlePullSample33 (d:=d) hb c, singleSamplingDegree26 hb hj, stop, sample]
    with l hs hD st sm
  intro dim m j D ε L e p a K _ _ σ n hn Ω hτ hU x ω h H F drop dist htwo
    forms scalar pool hq hdiv B hcB S
  letI : NeZero (m^(2*r)) := nz l
  letI : ∀ p : ↥pool, Fact p.val.Prime := fun p => ⟨(Finset.mem_filter.mp p.property).2⟩
  have hp : 0 < ε j := by unfold ε stageError; positivity
  have step := hs (m:=m) (j:=j) (D:=D) e row col p a σ U n hn Ω hτ hU x ω
    (w ∘ selectCol) ε hp
  have eq : diagonalTensor ℂ (2*r) (pureCoordinates (2*r) (w ∘ selectCol)) =
      pureCoordinates (2*r) w := by rw [diagonalTensor_pure, same]
  have move : ∀ a : (Fin (2*r) → Col I J) → ℂ,
      a = pureCoordinates (2*r) w →
      2 ≤ Module.finrank ℚ (equationSpace ℚ
        (stageForms (symmetryForms (Col I J) (2*r)) a H ε j)) := by
    intro a ha
    subst a
    exact htwo
  have rankDiag := move _ eq
  simp only [eq] at step
  refine ⟨?_,step st.2.2.1 drop dist rankDiag pool (aux l) hD hq hdiv B hcB⟩
  refine (AddSubgroup.index_map_equiv _ (permute (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) e) (m^(2*r)))).trans ?_
  obtain ⟨_,_,hsamp⟩ := sm.2.2.2.2.2.2.2
  have hm : m = sampledIndex forms pool (aux l) := sm.1
  suffices ∀ (hq' : aux l ∣ m^(2*r)) (hd' : ∀ p : ↥pool, p.val ∣ m^(2*r)),
      (samplingSubgroup scalar pool hq' hd' B).index = m from this hq hdiv
  rw [hm]
  intro _ _
  exact (hsamp B hcB).1
#print axioms singlePoincarePullNormalized33
end Q484.HeightGrid
