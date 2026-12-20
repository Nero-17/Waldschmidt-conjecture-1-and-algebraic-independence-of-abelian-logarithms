import Q484.QuantFull.ModelDen
import Q484.SignedFull.GuardActualWords19
import Q484.Katz.Entry77RowCut
import Q484.Crystal.GuardWeightedActual19
namespace Q484.HeightGrid
open Q484.Katz Q484.Height Q484.Height.MarkedProjection Q484.Tensor Q484.Smooth MvPolynomial NumberField
open scoped Classical NumberField
set_option maxHeartbeats 1500000
theorem guardActualCovered19 {I F V L S D U : Type} {J : I → Type}
    [NormedField F] [NumberField F] [DecidableEq F] [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L] (q cut : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] L] (ok : S → Prop) (v : S → Values (F:=F) J)
    (a : S → GuardCoords J (MvPolynomial V F)) (g : D → F →+* L) (pt : D → V → L)
    (shift : D → Equiv.Perm S) (except : D → U → Finset S)
    {Term : Type} {n : ℕ} (support : U → (Fin n → ℕ) → Finset Term)
    (coeff : U → (Fin n → ℕ) → Term → F)
    (words : U → (Fin n → ℕ) → Term → List (Unit × P J))
    {r order b : ℕ} (hq : 0 < q)
    (hc : ∀ u k, (∑ i, k i) ≤ order → ∀ t ∈ support u k,
      IdealClears (Ideal.span {(b:𝓞 F)}) (coeff u k t))
    (hl : ∀ u k, (∑ i, k i) ≤ order → ∀ t ∈ support u k, (words u k t).length ≤ r)
    (h : ∀ d u s, s ∉ except d u →
      let R := fun (n : ℕ) z Q => localPair 1 ((((q:ℝ)^2)⁻¹)^(cut+1))
        ((q:L)^n * g d z) (eval (pt d) (MvPolynomial.map (g d) Q))
      let A := a (shift d s)
      ok s ∧ R (0:ℕ) (v s).X A.X ∧ (∀ i, R 3 ((v s).B i) (A.B i)) ∧
      (∀ i, R 3 ((v s).W i) (A.W i)) ∧ (∀ i, R 6 ((v s).W' i) (A.W' i)) ∧
      (∀ i j, GuardInvSource19 q cut (g d) (pt d) ((v s).W i - (v s).U i j)⁻¹ (A.inv i j)) ∧
      (∀ i j, R 0 ((v s).Y i j) (A.Y i j)) ∧
      ∀ i j, R 0 ((v s).Y i j)⁻¹ (A.Yinv i j)) 
    {Z X : Type} (raw : Z → X → X → F) (poly : D → Z → X → X → MvPolynomial V F)
    (local₀ prec₀ : ℝ)
    (price : (2:ℝ)^local₀ * ((((q:ℝ)^2)⁻¹)^(cut+1)) ≤ (2:ℝ)^(-40*prec₀))
    (hb : 0 < b)
    (hint : ∀ d (z : 𝓞 F), ‖g d (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (fee : ‖((b*q^(6*r) : ℕ) : L)‖⁻¹ ≤ (2:ℝ)^local₀)
    (data : Z → X → X → U × S × (Fin n → ℕ))
    (good : ∀ d l i j, (data l i j).2.1 ∉ except d (data l i j).1)
    (small : ∀ l i j, (∑ t, (data l i j).2.2 t) ≤ order)
    (hr : ∀ l i j, let e := data l i j;
      raw l i j = entry77Expand (support e.1 e.2.2) (coeff e.1 e.2.2) (words e.1 e.2.2)
        (guardPure (denom J) (point (ok e.2.1) (v e.2.1))))
    (hp : ∀ d l i j, let e := data l i j;
      poly d l i j = entry77Expand (support e.1 e.2.2)
        (C ∘ guardScaleCoeff q (guardWeight J) (coeff e.1 e.2.2) (words e.1 e.2.2))
        (words e.1 e.2.2) ((a (shift d e.2.1)).approx True)) :
    ∀ d l i j, localPair ((2:ℝ)^local₀) ((2:ℝ)^(-40*prec₀))
      (g d (raw l i j)) (eval (pt d) (MvPolynomial.map (g d) (poly d l i j))) := by
  refine guardActualWords19 q cut ok v a g pt shift except support coeff words
    (r := r) (order := order) (b := b) hq hc hl h raw poly local₀ prec₀ price ?_ ?_
  · intro d u k hk t ht
    have cleared := (guardWeightedActual19 q cut ok v a g pt shift except support coeff words
      (r := r) (order := order) (b := b) hq hc hl h).1 u k hk t ht
    have hn : 0 < ‖((b*q^(6*r) : ℕ) : L)‖ := norm_pos_iff.mpr
      (Nat.cast_ne_zero.mpr (Nat.mul_pos hb (pow_pos hq _)).ne')
    exact (Q484.QuantTheta.local_clear_bound (g d) (hint d) cleared hn).trans fee
  · intro d l i j
    exact ⟨(data l i j).1, (data l i j).2.1, (data l i j).2.2, good d l i j,
      small l i j, hr l i j, hp d l i j⟩
#print axioms guardActualCovered19
end Q484.HeightGrid
