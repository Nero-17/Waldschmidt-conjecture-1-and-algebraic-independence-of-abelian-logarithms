import U29RoundingOperatorBudget
import U29FixedUntruncatedError

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression Q484.MovingCompare NumberField Polynomial
open scoped NumberField Classical Matrix.Norms.Operator
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

private theorem sharp_sum29 (n b C k r t : ℕ) (hC : C ≤ b) (hn : n ≤ 2^t) :
    (2:ℝ)^(-((b-C:ℕ):ℝ)+t+k+((t:ℝ)+r*t)) + (n:ℝ)*(1/2^b)*((2:ℝ)^r)^t ≤
      (2:ℝ)^(-(b:ℝ)+C+2*t+k+r*t+1) := by
  let x := -(b:ℝ)+C+2*t+k+r*t
  have hp : (0:ℝ) < 2 := by norm_num
  have eq : -((b-C:ℕ):ℝ)+t+k+((t:ℝ)+r*t) = x := by
    rw [Nat.cast_sub hC]
    unfold x
    ring
  rw [eq]
  have outer : (n:ℝ)*(1/2^b)*((2:ℝ)^r)^t ≤ (2:ℝ)^x := by
    have hn' : (n:ℝ) ≤ (2:ℝ)^t := by exact_mod_cast hn
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn' (by positivity : (0:ℝ) ≤ 1/2^b))
      (by positivity : (0:ℝ) ≤ ((2:ℝ)^r)^t)).trans ?_
    rw [← pow_mul,one_div,← Real.rpow_natCast,← Real.rpow_natCast,
      ← Real.rpow_natCast,← Real.rpow_neg hp.le,← Real.rpow_add hp,← Real.rpow_add hp,
      Nat.cast_mul]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold x
    linarith only [Nat.cast_nonneg (α := ℝ) C,Nat.cast_nonneg (α := ℝ) k,
      Nat.cast_nonneg (α := ℝ) t]
  refine (add_le_add le_rfl outer).trans_eq ?_
  change (2:ℝ)^x + 2^x = 2^(x+1)
  rw [Real.rpow_add hp x 1,Real.rpow_one,mul_two]

theorem u29_sharp_rounding_budget (State T : Type) [Fintype State] [Fintype T]
    (U s d ρ k : ℕ) (hU : 1024 ≤ U) (hs : s ≤ U) (hd : d ≤ 2^U)
    (hw : Fintype.card State + ρ ≤ 2^(2*U)) (hT : Fintype.card T ≤ 2^(U^2)) :
    let b : ℕ := 2^U
    let t := U^100
    let m := 2*k+5*U+6
    let r := (s+2)*m+5*U+2
    let L := 3*U+1
    let C := k+4*U+6+5*U+L+(2*k+2*L+5)*(s+1)
    C ≤ b →
    let bits := b-(k+4*U+6)
    let prec := b-C
    let M := (2:ℝ)^m
    let a := (2:ℝ)^(-((bits:ℝ)+((2*U:ℕ):ℝ)))
    let δ := (2:ℝ)^(-((prec:ℝ)+((5*U:ℕ):ℝ)))
    0 ≤ M ∧ 0 ≤ (prec:ℝ) ∧
    (Fintype.card State:ℝ)*((2:ℝ)^k+1/2^b) ≤ M ∧
    (2:ℝ)^k+1/2^b ≤ M ∧
    (Fintype.card State:ℝ)*(2^k+ρ*((2:ℝ)^k*2^k)+assignedDigitError ρ b k) ≤ M ∧
    0 ≤ a ∧ 1/(2:ℝ)^b ≤ a ∧ assignedDigitError ρ b k ≤ a ∧
    (Fintype.card State:ℝ)*a ≤ (2:ℝ)^(-(bits:ℝ)) ∧
    a ≤ (2:ℝ)^(-(bits:ℝ)) ∧ 0 ≤ δ ∧
    ((s:ℝ)+2)*M^(s+1)*(2:ℝ)^(-(bits:ℝ)) ≤ δ ∧
    Real.sqrt (Fintype.card (Entry s d))*δ ≤ (2:ℝ)^(-(prec:ℝ)) ∧
    (Fintype.card T:ℝ) ≤ (2:ℝ)^(t:ℝ) ∧
    (t:ℝ)*((2:ℝ)^r)^(t-1) ≤ (2:ℝ)^((t:ℝ)+r*t) ∧
    (2:ℝ)^(-(prec:ℝ)+t+k+((t:ℝ)+r*t)) + (Fintype.card T:ℝ)*(1/2^b)*((2:ℝ)^r)^t ≤
      (2:ℝ)^(-(b:ℝ)+C+2*t+k+r*t+1) := by
  intro b t m r L C hC bits prec M a δ
  have hc : Fintype.card State ≤ 2^(2*U) := (Nat.le_add_right _ _).trans hw
  have hr : ρ ≤ 2^(2*U) := (Nat.le_add_left _ _).trans hw
  have hbits : bits+k+2*(2*U)+6 ≤ b := by unfold bits; unfold C at hC; omega
  obtain ⟨left,right,station,ha,ep,digit,wide,narrow⟩ :=
    physicalStepBudget (Fintype.card State) (Fintype.card State) (fun _ : Unit => ρ)
      k b bits (2*U) hc hc (fun _ => hr) hbits
  have hM : (2:ℝ)^(2*k+2*(2*U)+5) ≤ M :=
    pow_le_pow_right₀ (by norm_num) (by unfold m; omega)
  have hpos : 0 ≤ M := by unfold M; positivity
  have size : s+2 ≤ 2^L := by
    have hl : L = 3*U+1 := rfl
    have h := Nat.lt_two_pow_self (n := L)
    omega
  obtain ⟨hδ,op,entry⟩ := physicalNormBudget s d k L (5*U) prec (physicalEntryCard hs hd) size
  have hprec : prec+5*U+L+(2*k+2*L+5)*(s+1) = bits := by
    unfold prec bits
    unfold C at hC ⊢
    omega
  rw [hprec] at op
  have hn : Fintype.card T ≤ 2^t := hT.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by omega : 0 < U) (by decide : 2 ≤ 100)))
  refine ⟨hpos,Nat.cast_nonneg _,left.trans hM,right.trans hM,(station ()).trans hM,
    ha,ep,digit (),wide,narrow,hδ,?_,entry,?_,?_,sharp_sum29 _ b C k r t hC hn⟩
  · have hm : M ≤ (2:ℝ)^(2*k+2*L+5) :=
      pow_le_pow_right₀ (by norm_num) (by unfold m L; omega)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hm (s+1)) (by positivity))
      (by positivity)).trans op
  · rw [Real.rpow_natCast]
    exact_mod_cast hn
  · rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_natCast,
      ← Nat.cast_mul,Real.rpow_natCast,pow_mul]
    have ht : (t:ℝ) ≤ (2:ℝ)^t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
    exact mul_le_mul ht (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.sub_le _ _))
      (by positivity) (by positivity)

#print axioms u29_sharp_rounding_budget

/-- Apply the sharp budget to the supplied arrays without changing the rounding. -/
theorem u29_sharp_fixed_error {κ Ω : Type} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    {s d : ℕ} (U ρ k N : ℕ) (hU : 1024 ≤ U) (hs : s ≤ U) (hd : d ≤ 2^U)
    (hw : Fintype.card κ + ρ ≤ 2^(2*U)) (hΩ : Fintype.card Ω ≤ 2^(U^2))
    (P : Ω → (Fin s → Fin 2) → ℕ → Matrix κ κ ℂ)
    (A : Ω → Matrix (EndIndex s d) κ ℂ) (B : Ω → Matrix κ (EndIndex s d) ℂ)
    (weight : Ω → ℂ)
    (M' : Ω → (Fin s → Fin 2) → ℕ → Matrix κ κ GaussianInt[X])
    (L' : Ω → Matrix (EndIndex s d) κ GaussianInt[X])
    (R' : Ω → Matrix κ (EndIndex s d) GaussianInt[X]) (q : Ω → GaussianInt[X]) :
    let b : ℕ := 2^U
    let t := U^100
    let m := 2*k+5*U+6
    let r := (s+2)*m+5*U+2
    let L := 3*U+1
    let C := k+4*U+6+5*U+L+(2*k+2*L+5)*(s+1)
    let T := fun i => roundChain (P i) (A i) (B i)
    let V := fun i w n => (M' i w n).map (gaussianEval gaussianPlus (b+b) 2)
    let A' := fun i => (L' i).map (gaussianEval gaussianPlus b 2)
    let B' := fun i => (R' i).map (gaussianEval gaussianPlus b 2)
    let p := fun x : ChainEntries s d t => ∑ i, weightedChain (q i) (M' i) (L' i) (R' i) x
    let step := (Fintype.card κ:ℝ)*(2^k+ρ*((2:ℝ)^k*2^k)+assignedDigitError ρ b k)
    ∀ Zpre : StationStreams s d t → ℝ, C ≤ b → t*(b+s*(b+b)+b)+b ≤ N →
    (∀ i, arrayNorm (T i) + 1 ≤ (2:ℝ)^r) →
    (∀ i, ‖weight i‖ ≤ (2:ℝ)^k) →
    (∀ i, ‖weight i - gaussianEval gaussianPlus N 2 (q i) *
      (2:ℂ)^(t*(b+s*(b+b)+b))‖ ≤ 1/2^b) →
    (∀ x : ChainEntries s d t, (∑ i, weight i * ∏ j, T i (x j)) =
      traceVector Zpre ((streamEntries s d t).symm x)) →
    (∀ i (j : Entry s d), ‖roundLeft (A i) j‖ ≤ (Fintype.card κ:ℝ)*((2:ℝ)^k+1/2^b) ∧
      ‖roundRight (B' i) j‖ ≤ (2:ℝ)^k+1/2^b ∧
      (∀ x y, ‖roundLeft (A i) j x y - roundLeft (A' i) j x y‖ ≤ 1/2^b) ∧
      ∀ x y, ‖roundRight (B i) j x y - roundRight (B' i) j x y‖ ≤ 1/2^b) →
    (∀ i w n, n < s → ‖P i w n‖ ≤ step ∧ ‖V i w n‖ ≤ step ∧
      ∀ x y, ‖P i w n x y - V i w n x y‖ ≤ assignedDigitError ρ b k) →
    frob (Zpre - u29Full N (p ∘ streamEntries s d t)) ≤
      (2:ℝ)^(-(b:ℝ)+C+2*t+k+r*t+1) := by
  intro b t m r L C T V A' B' p step Zpre hC hN ht hc hq hsum hep hst
  let bits := b-(k+4*U+6)
  let prec := b-C
  let a := (2:ℝ)^(-((bits:ℝ)+((2*U:ℕ):ℝ)))
  let δ := (2:ℝ)^(-((prec:ℝ)+((5*U:ℕ):ℝ)))
  obtain ⟨hm,hp,left,right,station,ha,ep,digit,wide,narrow,hδ,op,entry,card,amp,total⟩ :=
    u29_sharp_rounding_budget κ Ω U s d ρ k hU hs hd hw hΩ hC
  refine le_trans ?_ total
  refine u29_fixed_untruncated_error N b bits hN P A B weight M' L' R' q Zpre
    ((2:ℝ)^m) a δ ((2:ℝ)^r) prec t k ((t:ℝ)+r*t)
    hm ha hδ hp wide narrow op entry ?_ card amp hq ht hsum ?_ ?_
  · intro i
    rw [Real.rpow_natCast]
    exact hc i
  · intro i j
    obtain ⟨hl,hr,el,er⟩ := hep i j
    exact ⟨hl.trans left,hr.trans right,fun x y => (el x y).trans ep,
      fun x y => (er x y).trans ep⟩
  · intro i w n hn
    obtain ⟨h₁,h₂,h₃⟩ := hst i w n hn
    exact ⟨h₁.trans station,h₂.trans station,fun x y => (h₃ x y).trans digit⟩

#print axioms u29_sharp_fixed_error
end
end Q484.Unnumbered20
