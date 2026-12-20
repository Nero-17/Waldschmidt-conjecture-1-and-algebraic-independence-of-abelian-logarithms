import Q484.Unnumbered20.FirstWordBoundN7
import Q484.Unnumbered20.FirstVariableTightN7
import Q484.Smooth.WordDen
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

theorem firstWordJointN7 {M : ℕ → ℕ} {D : ℕ → ℝ}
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
    (d : ℕ) (B L R : ℝ)
    (ops : Fin (m*ℓ) × Bool → Matrix (Fin d) (Fin d) F)
    (out : Matrix (sliceEndpoint n m N ℓ) (Fin d) F)
    (input : Matrix (Fin d) (sliceEndpoint n m N ℓ) F)
    (A₀ : ℝ) (hA₀ : 0 ≤ A₀)
    (letters : ∀ (σ : F →ₐ[ℚ] ℂ) a i j, ‖σ (ops a i j)‖ ≤ A₀)
    (wordBudget : ∀ v : sliceWords m ℓ, ((d : ℝ)*A₀)^(word v).length ≤ B)
    (ho : ∀ (σ : F →ₐ[ℚ] ℂ) a i, ‖σ (out a i)‖ ≤ L)
    (hi : ∀ (σ : F →ₐ[ℚ] ℂ) j b, ‖σ (input j b)‖ ≤ R)
    (dp : ∀ t i j, (p : F) * ops t i j ∈ (integralClosure ℤ F).toSubring)
    (dq : ∀ a i, (q : F) * out a i ∈ (integralClosure ℤ F).toSubring)
    (dr : ∀ j b, (r : F) * input j b ∈ (integralClosure ℤ F).toSubring)
    (cost : Real.log ((p^(m*ℓ)*(q*r) : ℕ) : ℝ) / Real.log 2 +
      Real.logb 2 (max 1 (((d*d : ℕ) : ℝ) * (B * (L*R)))) ≤ H)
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
  filter_upwards [firstVariableTightN7 hm hd hr hl hk ha ha1 e C ext priced flat
    power slack fraction gain hs hf hg] with j hj
  try dsimp only
  intro F instF nf m n N ℓ hfield hdim0 hwidth fw p q r hp hq hr' H d B L R
    ops out input A₀ hA₀ letters wordBudget ho hi dp dq dr cost σ₀ hne approx reps hsep hbad w hw
    hOrig hw₀ core rep copies rank hdims shape model
  refine hj F m n N ℓ hfield hdim0 hwidth fw (p^(m*ℓ)) q r (pow_pos hp _) hq hr'
    H d B L R ops out input (firstWordBoundN7 ops hA₀ letters wordBudget) ho hi ?_ dq dr cost σ₀ hne approx reps hsep hbad w hw
    hOrig hw₀ core rep copies rank hdims shape model
  intro v i j
  have h := wordDen (L := m*ℓ) ops (fun t a b => idealClears_natCast (dp t a b))
    (word v) (by simp only [word_length, le_refl]) i j
  obtain ⟨z,hz⟩ := h ((p : 𝓞 F)^(m*ℓ))
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton (p : 𝓞 F))) _)
  rw [map_pow, map_natCast] at hz
  rw [Nat.cast_pow, hz]
  exact z.property

#print axioms firstWordJointN7
end Q484.Unnumbered

