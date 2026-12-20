import Q484.Crystal.GuardWeightedTorus19
import Q484.JointCrystal.Entry75JinCoordinateCut
import Q484.JointCrystal.Entry75JinMarkedCut
namespace Q484.HeightGrid
open Q484.Katz Q484.Height Q484.Height.MarkedProjection Q484.Tensor Q484.Smooth MvPolynomial NumberField
open Q484.HeightDisk
open scoped Classical NumberField
set_option maxHeartbeats 1500000
theorem guardWeightedJet19 {I F V L S D U : Type} {J : I → Type}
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
      ok s ∧ R (0:ℕ) (v s).X A.X ∧ (∀ i, ∃ (x y b g₂ t : F) (l : V),
        ‖g d x‖ ≤ (q:ℝ)^3 ∧ ‖g d y‖ ≤ ((q:ℝ)^3)^2 ∧
        ‖g d b‖ ≤ (q:ℝ)^3 ∧ ‖g d g₂ / 2‖ ≤ ((q:ℝ)^3)^3 ∧
        ‖g d t * pt d l‖ ≤ ((q:ℝ)^6)⁻¹ ∧
        g d ((v s).B i) = jetShift (initialB (g d x) (g d y) (g d b) (g d g₂)) (g d t * pt d l) 0 ∧
        g d ((v s).W i) = jetShift (initialX (g d x) (g d y) (g d b) (g d g₂)) (g d t * pt d l) 0 ∧
        g d ((v s).W' i) = jetShift (initialY (g d x) (g d y) (g d b) (g d g₂)) (g d t * pt d l) 0 ∧
        A.B i = jetCut (jinCoordinateLayer q 1 (initialB x y b g₂) t l) cut ∧
        A.W i = jetCut (jinMarkedLayer q x y b g₂ t l) cut ∧
        A.W' i = jetCut (jinCoordinateLayer q 2 (initialY x y b g₂) t l) cut) ∧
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
  refine guardWeightedTorus19 q cut ok v a g pt shift except support coeff words hq hc hl ?_
  intro d u s hs
  obtain ⟨ho,hx,hjet,hi,hy⟩ := h d u s hs
  refine ⟨ho,hx,?_,?_,?_,hi,hy⟩
  · intro i
    obtain ⟨x,y,b₀,g₂,t,l,hx₀,hy₀,hb,hg,ht,eb,_,_,pb,_,_⟩ := hjet i
    simp only [eb,pb]
    simpa only [pow_one] using entry75JinBCut q (g d) x y b₀ g₂ t l (pt d) cut hx₀ hy₀ hb hg ht
  · intro i
    obtain ⟨x,y,b₀,g₂,t,l,hx₀,hy₀,hb,hg,ht,_,ex,_,_,px,_⟩ := hjet i
    simp only [ex,px]
    exact entry75JinMarkedCut q (g d) x y b₀ g₂ t l (pt d) cut hx₀ hy₀ hb hg ht
  · intro i
    obtain ⟨x,y,b₀,g₂,t,l,hx₀,hy₀,hb,hg,ht,_,_,ey,_,_,py⟩ := hjet i
    simp only [ey,py]
    simpa only [← pow_mul, show (3:ℕ)*2 = 6 by decide] using
      entry75JinYCut q (g d) x y b₀ g₂ t l (pt d) cut hx₀ hy₀ hb hg ht
#print axioms guardWeightedJet19
end Q484.HeightGrid
