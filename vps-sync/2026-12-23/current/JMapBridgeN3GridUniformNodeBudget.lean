import Q484.Scales.Absorption
import Q484.Scales.CriterionBudget
import Q484.Unnumbered20.SecondCompletedGridN6
open Q484.Local
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192


open Q484.Perimeter
open NumberField Q484.Division
open IsDedekindDomain


/- At the N3Grid call to n3GridVariableCompletion take L = V → Fin size,
countBound = 3 * card V and enum = refl. Cast the natural card estimate
to reals for hl. Eliminate cap, grid, inj, poly, degree and the four
denominator/height hypotheses using the original N3Grid data at fixed H.
Use the same prefix for the remaining pointwise model and fit arguments. -/
theorem n3GridUniformNodeBudget {seq D : ℕ → ℕ} (paper : PaperScale seq D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (_ha : 0 < a) (E : ℝ)
    (V : Type) [Fintype V] [DecidableEq V] :
    ∀ᶠ i in atTop, ∀ d : ℕ,
    (d : ℝ) ≤ precision a (seq i) (D i) * smoothR (seq i)^E →
    let U := auxU k (seq i)
    let size := U^100*d+1
    U^100*d < size ∧ size ≤ seq i ^ 3 ∧
    Fintype.card (V → Fin size) ≤ 2^((3*Fintype.card V)*U) := by
  filter_upwards [paper.m_top.eventually (eventually_ge_atTop 2),
    paper.m_top.eventually (Q484.Scales.grid_size hk 1),
    (paper.U_R k (100 : ℕ) (show (0:ℝ) < 1 by norm_num)).def (show (0:ℝ) < 1 by norm_num),
    paper.precision_square a (E+1)] with i hm hb hu hp
  intro d hd
  have hr := smoothR_pos (seq i)
  rw [one_mul, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.rpow_natCast, abs_of_nonneg (by positivity : 0 ≤ (auxU k (seq i):ℝ)^100),
    abs_of_pos hr] at hu
  rw [Real.rpow_add hr, Real.rpow_one, ← mul_assoc] at hp
  have hmul := (mul_le_mul hd hu (by positivity) (le_trans (Nat.cast_nonneg d) hd)).trans hp
  have hnat : auxU k (seq i)^100*d ≤ seq i ^ 2 := by
    rw [Nat.mul_comm]
    exact_mod_cast hmul
  have hs := grid_degree_succ hm hnat
  refine ⟨Nat.lt_succ_self _, hs, ?_⟩
  rw [pow_one] at hb
  rw [Fintype.card_fun, Fintype.card_fin]
  refine (Nat.pow_le_pow_left (hs.trans (Nat.pow_le_pow_left hb 3)) (Fintype.card V)).trans ?_
  rw [← pow_mul, ← pow_mul]
  exact le_of_eq (congrArg (fun n : ℕ => (2:ℕ)^n) (by ring))

theorem n3GridRestrictNodes {F : Type} [Field F] [NumberField F]
    {V : Type} [Fintype V] [DecidableEq V] {n m N ℓ d M cap size : ℕ}
    (places : Finset (Ideal (𝓞 F))) (hs : size ≤ M^3) (hc : M^3 ≤ cap)
    (grid : Ideal (𝓞 F) → V → Fin cap → ℤ)
    (inj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (poly : Ideal (𝓞 F) → SliceArray n m N ℓ (MvPolynomial V F))
    (degree : ∀ v ∈ places, ∀ r c, (readMatrix (poly v) (r,c)).totalDegree ≤ d) :
    let sample := fun (v : Ideal (𝓞 F)) (j : V → Fin cap) =>
      (poly v).map (MvPolynomial.eval (fun a => (grid v a (j a) : F)))
    ∀ (height : ℝ) (den : Ideal (𝓞 F) → (V → Fin cap) → Ideal (𝓞 F))
    (den_ne : ∀ v ∈ places, ∀ i, den v i ≠ ⊥)
    (den_clear : ∀ v ∈ places, ∀ i a b, IdealClears (den v i) (sample v i a b))
    (arch : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (sample v i a b)‖) ≤ height)
    (den_bound : ∀ v ∈ places, ∀ i, normalizedLogNorm (den v i) / Real.log 2 ≤ height),
    let embed := fun j : V → Fin size => fun x => Fin.castLE (hs.trans hc) (j x)
    let small := fun v x => grid v x ∘ Fin.castLE (hs.trans hc)
    let node := fun (v : Ideal (𝓞 F)) (j : V → Fin size) =>
      (poly v).map (MvPolynomial.eval (fun x => (small v x (j x) : F)))
    let denom := fun v j => den v (embed j)
    Nonempty ((V → Fin size) ≃ (V → Fin size)) ∧
    (∀ v ∈ places, ∀ x, Function.Injective (small v x)) ∧
    (∀ v ∈ places, ∀ r c, (readMatrix (poly v) (r,c)).totalDegree ≤ d) ∧
    (∀ v ∈ places, ∀ j, denom v j ≠ ⊥) ∧
    (∀ v ∈ places, ∀ j a b, IdealClears (denom v j) (node v j a b)) ∧
    (∀ v ∈ places, ∀ j (σ : F →ₐ[ℚ] ℂ) a b, normalizedLogNorm (denom v j) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (node v j a b)‖) ≤ height) ∧
    (∀ v ∈ places, ∀ j, normalizedLogNorm (denom v j) / Real.log 2 ≤ height) := by
  intro sample height den hn hcl ha hb embed small node denom
  refine ⟨⟨Equiv.refl _⟩, ?_, degree, fun v hv j => hn v hv (embed j),
    fun v hv j => hcl v hv (embed j), fun v hv j => ha v hv (embed j),
    fun v hv j => hb v hv (embed j)⟩
  intro v hv x i j hij
  have eqCap : Fin.castLE (hs.trans hc) i = Fin.castLE (hs.trans hc) j := inj v hv x hij
  have eqVal := congrArg (fun t : Fin cap => t.val) eqCap
  exact Fin.ext eqVal

#print axioms n3GridUniformNodeBudget
#print axioms n3GridRestrictNodes

end Q484.Unnumbered20
