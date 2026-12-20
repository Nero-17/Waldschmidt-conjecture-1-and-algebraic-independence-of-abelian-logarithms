import Q484.SignedDirection.UnifiedGuardScaleWord
import Q484.JointCrystal.Entry75JinGuardShift
namespace Q484.HeightGrid
open Q484.Katz Q484.Height Q484.Height.MarkedProjection Q484.Tensor Q484.Smooth MvPolynomial NumberField
open scoped Classical NumberField
set_option maxHeartbeats 1500000
theorem guardWeighted {I F V L S D U : Type} {J : I → Type}
    [Field F] [NumberField F] [NormedField L] (q cut : ℕ) (ok : S → Prop) (v : S → Values (F:=F) J)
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
      (∀ i j, R 0 ((v s).W i - (v s).U i j)⁻¹ (A.inv i j)) ∧
      (∀ i j, R 0 ((v s).Y i j) (A.Y i j)) ∧
      ∀ i j, R 0 ((v s).Y i j)⁻¹ (A.Yinv i j)) :
    let c := fun u k => guardScaleCoeff q (guardWeight J) (coeff u k) (words u k)
    let pure := fun s i => (q:F)^guardWeight J i * guardPure (denom J) (point (ok s) (v s)) i
    let approx := fun s => (a s).approx True
    (∀ u k, (∑ i, k i) ≤ order → ∀ t ∈ support u k,
      IdealClears (Ideal.span {((b*q^(6*r):ℕ):𝓞 F)}) (c u k t)) ∧
    (∀ (τ : F →+* ℂ) u k t, ‖τ (c u k t)‖ ≤ ‖τ (coeff u k t)‖) ∧
    (∀ u s k, entry77Expand (support u k) (c u k) (words u k) (pure s) =
      entry77Expand (support u k) (coeff u k) (words u k) (guardPure (denom J) (point (ok s) (v s)))) ∧
    ∀ d u s, s ∉ except d u → ∀ i, localPair 1 ((((q:ℝ)^2)⁻¹)^(cut+1))
      (g d (pure s i)) (eval (pt d) (MvPolynomial.map (g d) (approx (shift d s) i))) := by
  intro c pure approx
  refine ⟨?_,?_,?_,guardShiftPairs q cut ok v a g pt shift except h⟩
  · intro u k hk t ht
    exact guardScaleClear hq _ (guardWeight_le J) _ _ _ (hl u k hk t ht) (hc u k hk t ht)
  · intro τ u k t
    exact guardScaleArch hq _ _ _ _ τ
  · intro u s k
    exact guardScaleIdentity hq _ _ _ _ _
#print axioms guardWeighted
end Q484.HeightGrid
