import Q484.Katz.Entry77RowCut
import Q484.Crystal.GuardWeightedActual19
namespace Q484.HeightGrid
open Q484.Katz Q484.Height Q484.Height.MarkedProjection Q484.Tensor Q484.Smooth MvPolynomial NumberField
open scoped Classical NumberField
set_option maxHeartbeats 1500000
theorem guardActualWords19 {I F V L S D U : Type} {J : I → Type}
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
    (bound : ∀ d u (k : Fin n → ℕ), (∑ i, k i) ≤ order → ∀ t ∈ support u k,
      ‖g d (guardScaleCoeff q (guardWeight J) (coeff u k) (words u k) t)‖ ≤ (2:ℝ)^local₀)
    (cover : ∀ d l i j, ∃ u s, ∃ k : Fin n → ℕ, s ∉ except d u ∧ (∑ i, k i) ≤ order ∧
      raw l i j = entry77Expand (support u k) (coeff u k) (words u k)
        (guardPure (denom J) (point (ok s) (v s))) ∧
      poly d l i j = entry77Expand (support u k)
        (C ∘ guardScaleCoeff q (guardWeight J) (coeff u k) (words u k)) (words u k)
        ((a (shift d s)).approx True)) :
    ∀ d l i j, localPair ((2:ℝ)^local₀) ((2:ℝ)^(-40*prec₀))
      (g d (raw l i j)) (eval (pt d) (MvPolynomial.map (g d) (poly d l i j))) := by
  have rows := guardWeightedActual19 q cut ok v a g pt shift except support coeff words
    (r := r) (order := order) (b := b) hq hc hl h
  intro d l i j
  obtain ⟨u,s,k,hs,hk,hr,hp⟩ := cover d l i j
  rw [hr,hp,← rows.2.2.1 u s k]
  let val₀ := fun t => (q:F)^guardWeight J t * guardPure (denom J) (point (ok s) (v s)) t
  exact entry77RowCut (g d) (pt d) (support u k)
    (guardScaleCoeff q (guardWeight J) (coeff u k) (words u k)) (words u k)
    val₀ ((a (shift d s)).approx True) (g d ∘ val₀) (g d ∘ val₀)
    local₀ prec₀ ((((q:ℝ)^2)⁻¹)^(cut+1)) (by positivity) price
    (bound d u k hk) (fun _ => rfl) (rows.2.2.2 d u s hs) rfl
#print axioms guardActualWords19
end Q484.HeightGrid


