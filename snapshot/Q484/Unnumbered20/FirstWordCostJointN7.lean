import Q484.Unnumbered20.FirstWordJointN7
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

theorem firstWordCostJointN7 {M : ℕ → ℕ} {D : ℕ → ℝ}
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
    (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr' : 0 < r) (H : ℝ)
    (d : ℕ) (P Q S W X Y Z : ℝ)
    (ops : Fin (m*ℓ) × Bool → Matrix (Fin d) (Fin d) F)
    (out : Matrix (sliceEndpoint n m N ℓ) (Fin d) F)
    (input : Matrix (Fin d) (sliceEndpoint n m N ℓ) F)
    (letters : ∀ (σ : F →ₐ[ℚ] ℂ) a i j, ‖σ (ops a i j)‖ ≤ (2:ℝ)^X)
    (ho : ∀ (σ : F →ₐ[ℚ] ℂ) a i, ‖σ (out a i)‖ ≤ (2:ℝ)^Y)
    (hi : ∀ (σ : F →ₐ[ℚ] ℂ) j b, ‖σ (input j b)‖ ≤ (2:ℝ)^Z)
    (dp : ∀ t i j, (p : F) * ops t i j ∈ (integralClosure ℤ F).toSubring)
    (dq : ∀ a i, (q : F) * out a i ∈ (integralClosure ℤ F).toSubring)
    (dr : ∀ j b, (r : F) * input j b ∈ (integralClosure ℤ F).toSubring)
    (bp : (p : ℝ) ≤ (2:ℝ)^P) (bq : (q : ℝ) ≤ (2:ℝ)^Q)
    (br : (r : ℝ) ≤ (2:ℝ)^S) (bd : (d : ℝ) ≤ (2:ℝ)^W)
    (budget : (((m*ℓ : ℕ) : ℝ)*P + (Q+S)) +
      max 0 ((W+W) + (((m*ℓ : ℕ) : ℝ)*(W+X) + (Y+Z))) ≤ H)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (approx : let X : EuclideanSpace ℂ (ReadIndex n m N ℓ) :=
        WithLp.toLp 2 (fun z => σ₀ (readMatrix (sliceMatrix ops word out input) z))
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
        (rank σ) cap ((2 : ℝ)^(-scale)) ((sliceMatrix ops word out input).map σ)), False := by
  intro power slack fraction gain hs hf hg
  filter_upwards [firstWordJointN7 hm hd hr hl hk ha ha1 e C ext priced flat
    power slack fraction gain hs hf hg] with j hj
  try dsimp only
  intro F instF nf m n N ℓ hfield hdim0 hwidth fw p q r hp hq hr' H d P Q S W X Y Z
    ops out input letters ho hi dp dq dr bp bq br bd budget σ₀ hne approx reps hsep hbad w hw
    hOrig hw₀ core rep copies rank hdims shape model
  have two : (0 : ℝ) < 2 := by norm_num
  have mulBound {x y a b : ℝ} (hy : 0 ≤ y) (hx : x ≤ (2:ℝ)^a)
      (hy' : y ≤ (2:ℝ)^b) : x*y ≤ (2:ℝ)^(a+b) := by
    rw [Real.rpow_add two]
    exact mul_le_mul hx hy' hy (by positivity)
  have powBound {x a : ℝ} (hx : 0 ≤ x) (he : x ≤ (2:ℝ)^a) :
      x^(m*ℓ) ≤ (2:ℝ)^(((m*ℓ : ℕ) : ℝ)*a) := by
    rw [mul_comm _ a, Real.rpow_mul two.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ hx he _
  have logBound {x a : ℝ} (hx : 0 < x) (he : x ≤ (2:ℝ)^a) :
      Real.log x / Real.log 2 ≤ a := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    have h := Real.log_le_log hx he
    rw [Real.log_rpow two] at h
    exact h
  refine hj F m n N ℓ hfield hdim0 hwidth fw p q r hp hq hr' H d
    ((2:ℝ)^(((m*ℓ : ℕ) : ℝ)*(W+X))) ((2:ℝ)^Y) ((2:ℝ)^Z)
    ops out input ((2:ℝ)^X) (by positivity) letters ?_ ho hi dp dq dr ?_
    σ₀ hne approx reps hsep hbad w hw hOrig hw₀ core rep copies rank hdims shape model
  · intro v
    rw [word_length]
    exact powBound (by positivity) (mulBound (by positivity) bd le_rfl)
  · refine le_trans (add_le_add ?_ ?_) budget
    · apply logBound (by positivity)
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul]
      exact mulBound (by positivity) (powBound (by positivity) bp)
        (mulBound (by positivity) bq br)
    · unfold Real.logb
      apply logBound (by positivity)
      apply max_le
      · exact Real.one_le_rpow (by norm_num) (le_max_left _ _)
      · rw [Nat.cast_mul]
        refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (le_max_right _ _))
        exact mulBound (by positivity) (mulBound (by positivity) bd bd)
          (mulBound (by positivity) le_rfl (mulBound (by positivity) le_rfl le_rfl))

#print axioms firstWordCostJointN7
end Q484.Unnumbered
