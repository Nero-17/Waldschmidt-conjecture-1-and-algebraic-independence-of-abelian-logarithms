import Q484.Unnumbered20.FirstVariableDenN6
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

theorem firstVariableFactorN7 {M : ℕ → ℕ} {D : ℕ → ℝ}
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
    (d : ℕ) (B L R : ℝ) (hB : 0 ≤ B)
    (ops : Fin (m*ℓ) × Bool → Matrix (Fin d) (Fin d) F)
    (out : Matrix (sliceEndpoint n m N ℓ) (Fin d) F)
    (input : Matrix (Fin d) (sliceEndpoint n m N ℓ) F)
    (hop : ∀ (σ : F →ₐ[ℚ] ℂ) (w : sliceWords m ℓ) i j,
      ‖σ (((word w).map ops).prod i j)‖ ≤ B)
    (ho : ∀ (σ : F →ₐ[ℚ] ℂ) a i, ‖σ (out a i)‖ ≤ L)
    (hi : ∀ (σ : F →ₐ[ℚ] ℂ) j b, ‖σ (input j b)‖ ≤ R)
    (dp : ∀ (w : sliceWords m ℓ) i j,
      (p : F) * ((word w).map ops).prod i j ∈ (integralClosure ℤ F).toSubring)
    (dq : ∀ a i, (q : F) * out a i ∈ (integralClosure ℤ F).toSubring)
    (dr : ∀ j b, (r : F) * input j b ∈ (integralClosure ℤ F).toSubring)
    (cost : Real.log ((p*(q*r) : ℕ) : ℝ) / Real.log 2 +
      Real.logb 2 (max 1 ((Fintype.card (sliceWords m ℓ × sliceWords m ℓ × Fin d × Fin d) : ℝ) * (B * (L*R)))) ≤ H)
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
  filter_upwards [firstVariableDenN6 hm hd hr hl hk ha ha1 e C ext priced flat
    power slack fraction gain hs hf hg] with j hj
  try dsimp only
  intro F instF nf m n N ℓ hfield hdim0 hwidth fw p q r hp hq hr' H d B L R hB
    ops out input hop ho hi dp dq dr cost σ₀ hne approx reps hsep hbad w hw
    hOrig hw₀ core rep copies rank hdims shape model
  let T := sliceWords m ℓ × sliceWords m ℓ × Fin d × Fin d
  let e := (Fintype.equivFin T).symm
  let a : Row m ℓ → T → F := fun i z =>
    if z.1 = sliceBits m ℓ (i 1) then
      if z.2.1 = sliceBits m ℓ (i 2) then
        ((word (sliceBits m ℓ (i 0))).map ops).prod z.2.2.1 z.2.2.2
      else 0
    else 0
  let b : T → Col n m N ℓ → F := fun z j =>
    out ((Fintype.equivFin _).symm (j 0), z.1) z.2.2.1 *
      input z.2.2.2 ((Fintype.equivFin _).symm (j 1), z.2.1)
  let A : Matrix (Row m ℓ) (Fin (Fintype.card T)) F := Matrix.of fun i z => a i (e z)
  let P : Matrix (Fin (Fintype.card T)) (Col n m N ℓ) F := Matrix.of fun z j => b (e z) j
  refine hj F m n N ℓ hfield hdim0 hwidth fw (sliceMatrix ops word out input)
    p (q*r) hp (Nat.mul_pos hq hr') H (Fintype.card T) B (L*R) A P ?_ ?_ ?_ ?_ ?_
    cost σ₀ hne approx reps hsep hbad w hw hOrig hw₀ core rep copies rank hdims shape model
  · intro i j
    rw [Matrix.mul_apply]
    change _ = ∑ z, a i (e z) * b (e z) j
    rw [show (∑ z, a i (e z) * b (e z) j) = ∑ z : T, a i z * b z j from
      e.sum_comp (fun z => a i z * b z j)]
    simp only [T, Fintype.sum_prod_type, a, b, ite_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      readMatrix, sliceCoords, Equiv.coe_fn_mk, sliceMatrix, Matrix.of_apply,
      Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  · intro σ i z
    simp only [A, Matrix.of_apply, a]
    split_ifs
    · exact hop σ _ _ _
    all_goals simpa using hB
  · intro σ z j
    simp only [P, Matrix.of_apply, b, map_mul, norm_mul]
    exact mul_le_mul (ho σ _ _) (hi σ _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (ho σ ((Fintype.equivFin _).symm (j 0), (e z).1) (e z).2.2.1))
  · intro i z
    simp only [A, Matrix.of_apply, a]
    split_ifs
    · exact dp _ _ _
    all_goals simp
  · intro z j
    simp only [P, Matrix.of_apply, b, Nat.cast_mul]
    rw [mul_mul_mul_comm]
    exact (integralClosure ℤ F).toSubring.mul_mem (dq _ _) (dr _ _)

#print axioms firstVariableFactorN7
end Q484.Unnumbered
