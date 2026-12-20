import Q484.Crystal.GuardWeightedActual19
import Q484.JointCrystal.Entry75JinTorusInitial
namespace Q484.HeightGrid
open Q484.HeightDisk Q484.Tensor MvPolynomial NormedSpace
variable {F L V : Type} [NormedField F] [CharZero F] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2500000

inductive GuardTorusSource19 (p cut : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : F →+* L) (pt : V → L) : F → MvPolynomial V F → MvPolynomial V F → Prop where
  | actual (ρ s : F) (S : PowerSeries F) (x y b g₂ : F) (i j : V) 
    (hρ : ‖g ρ‖ = 1) (hs : UnitBound ((p:ℝ)^3) (scalarSeries (PowerSeries.map g S)))
    (hx : ∀ m, ‖initialX (g x) (g y) (g b) (g g₂) m‖ ≤ ((p:ℝ)^3)^(m+1))
    (hb : ‖g b‖ ≤ (p:ℝ)^3)
    (hq : ‖pt i‖ ≤ ((p:ℝ)^39)⁻¹) (hg : ‖g s * pt j‖ ≤ ((p:ℝ)^2)⁻¹)
    (Y : F) (he : g Y = g ρ * exp (g s * pt j) *
      hValue (initialH (PowerSeries.map g S) (g x) (g y) (g b) (g g₂)) (pt i))
    : GuardTorusSource19 p cut g pt Y
      (jinTorusPoly ρ s (initialH S x y b g₂) i j cut true)
      (jinTorusPoly ρ s (initialH S x y b g₂) i j cut false)

theorem GuardTorusSource19.pairs {p cut : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    {g : F →+* L} {pt : V → L} {Y : F} {Q Q' : MvPolynomial V F}
    (h : GuardTorusSource19 p cut g pt Y Q Q') :
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1)) (g Y) (eval pt (MvPolynomial.map g Q)) ∧
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1)) (g Y⁻¹) (eval pt (MvPolynomial.map g Q')) := by
  cases h with
  | actual ρ s S x y b g₂ i j hρ hs hx hb hq hg Y he =>
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
    have hz : ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹ :=
      hq.trans (inv_anti₀ (by positivity : (0:ℝ) < (p:ℝ)^6)
        (pow_le_pow_right₀ hp1 (by norm_num : 6 ≤ (39:ℕ))))
    have both := entry75JinTorusInitial p g ρ s S x y b g₂ i j pt cut hρ hs hx hb hz hg Y he
    exact ⟨both true, both false⟩
end Q484.HeightGrid
namespace Q484.HeightGrid
open Q484.Katz Q484.Height Q484.Height.MarkedProjection Q484.Tensor Q484.Smooth MvPolynomial NumberField
open scoped Classical NumberField
set_option maxHeartbeats 1500000
theorem guardWeightedTorus19 {I F V L S D U : Type} {J : I → Type}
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
      ∀ i j, GuardTorusSource19 q cut (g d) (pt d) ((v s).Y i j) (A.Y i j) (A.Yinv i j)) :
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
  refine guardWeightedActual19 q cut ok v a g pt shift except support coeff words hq hc hl ?_
  intro d u s hs
  obtain ⟨ho,hx,hb,hw,hw',hi,hy⟩ := h d u s hs
  refine ⟨ho,hx,hb,hw,hw',hi,?_,?_⟩
  · intro i j
    simpa only [pow_zero,one_mul] using (hy i j).pairs.1
  · intro i j
    simpa only [pow_zero,one_mul] using (hy i j).pairs.2
#print axioms guardWeightedTorus19
end Q484.HeightGrid
