import Q484.Unnumbered20.FirstVariableMatrixN6
import Q484.Smooth.Principal
namespace Q484.Unnumbered
open Q484.TraceComplex Q484.Local
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

theorem firstVariableDenN6 {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    (e : ℕ) (C : ℝ)
    (ext : n6InjectiveExtension)
    (priced : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y) :
    ∀ (power : ℕ) (slack fraction gain : ℕ → ℝ),
    slack =o[atTop] (fun i => 1 / (auxU k (M i):ℝ)^201) →
    fraction =o[atTop] (fun i => ((auxU k (M i):ℝ)^500)⁻¹) →
    Tendsto gain atTop atTop → ∀ᶠ j in atTop,
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
    let scale := (M j:ℝ) * D j ^ (2*α)
    let radius := smoothR (M j)
    let cap := (2:ℝ)^(M j ^ power)
    ∀ (F : Type) [Field F] [NumberField F] (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ))
    (hwidth : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (U:ℝ)/2)
    (fw : Q484.Local.complexBallApproximation F)
    (samples : SliceArray n m N ℓ F)
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (H : ℝ)
    (d : ℕ) (B L : ℝ)
    (A : Matrix (Row m ℓ) (Fin d) F)
    (P : Matrix (Fin d) (Col n m N ℓ) F)
    (factor : ∀ i j, readMatrix samples (i,j) = (A * P) i j)
    (left : ∀ (σ : F →ₐ[ℚ] ℂ) i r, ‖σ (A i r)‖ ≤ B)
    (right : ∀ (σ : F →ₐ[ℚ] ℂ) r j, ‖σ (P r j)‖ ≤ L)
    (denA : ∀ i r, (p : F) * A i r ∈ (integralClosure ℤ F).toSubring)
    (denP : ∀ r j, (q : F) * P r j ∈ (integralClosure ℤ F).toSubring)
    (cost : Real.log ((p*q : ℕ) : ℝ) / Real.log 2 +
      Real.logb 2 (max 1 ((d : ℝ) * (B * L))) ≤ H)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (approx : let X : EuclideanSpace ℂ (ReadIndex n m N ℓ) :=
        WithLp.toLp 2 (fun z => σ₀ (readMatrix samples z))
      let Z : EuclideanSpace ℂ (ReadIndex n m N ℓ) :=
        WithLp.toLp 2 (fun z => stationIdentity z.1 z.2)
      ‖X - Z‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖)
    (reps : Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ σ, σ ∈ reps → conjEmbedding σ ∉ reps)
    (hbad : ¬represented reps σ₀)
    (w : ℝ) (hw : w * (Module.finrank ℚ F : ℝ) ≤ 2 * (reps.card : ℝ))
    (hOrig : H ≤ (M j:ℝ) * radius^C) (hw₀ : (D j)^(-α) ≤ w)
    (core rep copies rank : (F →ₐ[ℚ] ℂ) → ℕ)
    (hdims : ∀ σ, represented reps σ →
      core (conjEmbedding σ) = core σ ∧ rep (conjEmbedding σ) = rep σ ∧
      copies (conjEmbedding σ) = copies σ ∧ rank (conjEmbedding σ) = rank σ)
    (shape : ∀ σ,
      let A := copies σ
      let I := rep σ
      let H := core σ
      0 < A ∧ 0 < I ∧ 0 < H ∧
      logb 2 ((A:ℝ)*I*H) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + slack j ∧
      gain j ≤ (((m*ℓ:ℕ):ℝ) - logb 2 A - 2 * logb 2 H) / logb 2 U ∧
      (rank σ:ℝ) / ((A:ℝ)*I*H) ≤ fraction j)
    (model : ∀ σ, σ ∈ reps →
      RawModel (Fin (core σ)) (Fin (rep σ)) n m N ℓ (copies σ)
        (rank σ) cap ((2 : ℝ)^(-scale)) (samples.map σ)), False := by
  intro power slack fraction gain hs hf hg
  filter_upwards [firstVariableMatrixN6 hm hd hr hl hk ha ha1 e C ext priced flat
    power slack fraction gain hs hf hg] with j hj
  try dsimp only
  intro F instF nf m n N ℓ hfield hdim0 hwidth fw samples p q hp hq
    H d B L A P factor left right denA denP cost σ₀ hne approx reps hsep hbad w hw hOrig hw₀ core rep copies rank hdims shape model
  refine hj F m n N ℓ hfield hdim0 hwidth fw samples
    (Ideal.span {((p*q : ℕ) : 𝓞 F)}) (natCast_span_ne_bot (Nat.mul_pos hp hq)) ?_
    H d B L A P factor left right (by rw [normalizedLogNorm_natCast]; exact cost)
    σ₀ hne approx reps hsep hbad w hw hOrig hw₀ core rep copies rank hdims shape model
  intro a b
  let j' := (sliceCoords n m N ℓ).symm (a.1,a.2,b)
  have eq : readMatrix samples (j'.1,j'.2) = samples a b := by
    change readMatrix samples j' = _
    simp only [j', readMatrix, Equiv.apply_symm_apply, Prod.mk.eta]
  rw [← eq, factor, Matrix.mul_apply]
  apply idealClears_natCast
  rw [Nat.cast_mul, Finset.mul_sum]
  apply (integralClosure ℤ F).toSubring.sum_mem
  intro r _
  rw [mul_mul_mul_comm]
  exact (integralClosure ℤ F).toSubring.mul_mem (denA _ r) (denP r _)

#print axioms firstVariableDenN6
end Q484.Unnumbered
