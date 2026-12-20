import Q484.TraceFull.Cost
import Q484.Unnumbered20.SecondBoundaryN6
import Q484.TraceFull.AsymSample
import Q484.TraceFull.AsymTerms
import Q484.TraceFull.Total
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter
open NumberField Q484.Division
theorem second_envelopeN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C e : ℕ)
    (fieldBound E countBound : ℝ) (hE : 0 ≤ E) :
    ∃ β : ℝ, 0 < β ∧
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, InjectivePlacementN6 T)
    (plane : Q484.HeightFull.N6Plane) (complete : Set ImageTarget)
    (extend : ∀ T ∈ complete, ∀ (S : Type) [Fintype S] (q : S → T.Y),
      ∃ U ∈ targets, ∃ p : S → U.Y,
        (∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j)) ∧
        ∀ (D : S → Type) (fin : ∀ i, Fintype (D i)) (V : (∀ i, D i) → ℂ),
          V ≠ 0 → @ImageTarget.cost U S _ p D fin V = @ImageTarget.cost T S _ q D fin V)
    (cat : ∀ T ∈ targets, ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
      (∀ u v, T.dist u v = dist u v) ∧
      ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
        dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2) (terminal : n6BoundaryIntegral complete)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (scale : ℝ)
    (prime : ℕ) [Fact prime.Prime]
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(prime : ℤ)}))
    (hf : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ fieldBound*(seq i:ℝ)^e)
    (hl : (Fintype.card L:ℝ) ≤ (2:ℝ)^(countBound*u))
    (hc : Fintype.card (Row m ℓ × Col n m N ℓ) ≤ 2^(3*stage))
    (htall : (seq i:ℝ) ≤ scale) (hq : (q:ℝ) ≤ scale)
    (height : ℝ) (hh : height ≤ scale * smoothR (seq i)^E)
    (radius : ℝ) (heqr : radius = smoothR (seq i))
    (hw : (2 : ℝ)^(scale * radius^(β + 0 + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + 0 + 2)) ≤ 2^digits)
    (fw : Q484.Local.complexBallApproximation F)
    (imag : F) (himag : imag ^ 2 = -1)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (ξ : F) (raw : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (c : Ideal (𝓞 F) → L → F)
    (res : ∀ M ∈ places, M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F)
        (ξ * (raw j - ∑ i, c M i * (fun j : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) => ∏ k : Fin t, readMatrix (sample M i) (j.1 k, j.2 k)) j)))
    (out : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ places → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F) (ξ * raw j))
    (env : ∀ v ∈ places, ∀ i, Q484.Local.jointEnvelope
      (fun z => ∃ j, readMatrix (sample v i) j = z) (height * Real.log 2))
    (M : ℝ) (hm : M = Real.sqrt (Fintype.card (Row m ℓ × Col n m N ℓ)) * (2:ℝ)^height)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (exponent : ℝ) (higher : β + 0 + 3 < exponent)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ exponent))) ((sample v i).map σ))
    (a₀ : ℝ)
    (orig : ‖traceVector (identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t ∘
      streamEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t) - rawVector ξ raw‖ ≤ a₀)
    (ha₀ : a₀ ≤ (2:ℝ)^(-(u^380))), False := by
  obtain ⟨β,hβ,sampleBound⟩ := asymSample paper hk e fieldBound E countBound hE
  refine ⟨β,hβ,?_⟩
  filter_upwards [second_boundary_obstructionN6 paper hk ha C, sampleBound,
    asymTerms paper hk e fieldBound countBound, paper.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop 8)] with i source sb terms pos large
  intro stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd places ne scale prime hprime hover hf hl hc htall hq height hh radius heqr hw hw'
    fw imag himag hplaces ξ raw sample c res out env M hm hx exponent higher model a₀ orig ha₀
  subst radius M
  obtain ⟨card,termsBound⟩ := terms F L prime places hplaces hover hf hl
  obtain ⟨discBound,sizeBound,y,hy,hy'⟩ := sb (Row m ℓ) (Col n m N ℓ) L F places q t scale height htall hq le_rfl hh hf hc card hl
  have hp : 0 < scale := lt_of_lt_of_le (by exact_mod_cast (show 0 < seq i from pos)) htall
  change 8 ≤ smoothR (seq i) at large
  have err := totalDiscExplicit (L:=L) places hp.le large (le_refl (0:ℝ)) higher hy hy'
  refine source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets data plane complete extend cat terminal
    sizes hwidth hn hN hgrid budget hC hB hd places scale (smoothR (seq i)) β 0 hw hw'
    fw imag himag hplaces ξ raw sample c res out hp (by linarith only [large]) ?_ ?_ _ (by positivity) hx sizeBound
    exponent model a₀ orig ?_ ha₀ termsBound
  · simp [AlgHom.card]
  · intro v hv j ht
    refine (sample_disc_bound q t (readMatrix (sample v j)) _
      (fun z r => (z.1 r,z.2 r)) (fun _ => rfl) (env v hv j) ht).trans ?_
    rw [mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
    exact discBound
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using err

#print axioms second_envelopeN6
end Q484.Unnumbered20
