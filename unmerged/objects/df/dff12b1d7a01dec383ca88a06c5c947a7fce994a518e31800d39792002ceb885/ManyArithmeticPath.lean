import Q484.JointCrystal.ManyArithmeticScale
import Q484.Criterion.PathNetwork
namespace Q484.JointCrystal
open Q484.Quant Q484.Scales Filter Q484.Readout Q484.Spectral Q484.Criterion Polynomial Real

set_option maxHeartbeats 1600000 in
theorem many_arithmetic_path {m₀ D₀ : ℕ → ℕ} (scale : PaperScale m₀ D₀) {k : ℕ} (hk : 0 < k)
    (e₀ g : ℕ) :
    ∀ᶠ n in atTop, let m := m₀ n; let U := auxU k m; let r := m^(g+3)
    let budget := (2:ℝ)^(-((U:ℝ)^390))
    ∀ {S A σ I J L Paths : Type} [Fintype Paths] [Fintype S] {B : S → Type}
    [∀ i, Fintype (B i)] [Fintype J] [Fintype L] [Nonempty L] [Nonempty A]
    {E I₀ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (Z : I₀ → E)
    (t s : ℕ) (z : L ⊕ σ → ℂ)
    (left right : L → I → Paths → σ) (l r₀ : L → I → Paths → Fin s → σ),
    let d := 1 + t * (2 + 2*s)
    let mass := (Fintype.card L : ℝ) * (Fintype.card Paths : ℝ)^t
    let a : L → MvPolynomial (L ⊕ σ) ℤ := pathWeight σ
    let T := pathEntry left right l r₀
    ∀ (coord : J → Fin t → I) (legs : J ≃ (∀ i, B i))
    (φ : A → ((∀ i, B i) → ℂ) → ℝ)
    (χ : A → ∀ n : ℕ, ((∀ i, Fin n → B i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (sumSites : ∀ b, SiteSum B (PairedIndex r d L) (φ b))
    (powSites : ∀ b (n k : ℕ), SiteSum (fun i => Fin n → B i) (Fin (n*k+1)) (χ b n))
    (D base overhead : ℝ) (hD : 0 < D) (hb : 0 ≤ base)
    (ho : D * (log (Fintype.card (PairedIndex r d L)) / log 2) ≤ overhead)
    (value : (J → ℝ) → ℝ)
    (hv : ∀ z, value z = ⨆ b, D * (log (φ b (fun j => (z (legs.symm j) : ℂ))) / log 2))
    (Y : EuclideanSpace ℂ J) (entry : ℝ)
    (hB : 1 ≤ entry) (hz : ∀ i, ‖z i‖ + 2 / (2:ℝ)^r ≤ entry) (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (hY : Y = traceVector (fun j =>
      let y := MvPolynomial.eval₂ (Int.castRingHom ℂ) z (networkPower t a T (coord j))
      (y + star y).re))
    (rows : Real.sqrt (Fintype.card J) ≤ (2:ℝ)^(U^e₀)) (count : mass ≤ (2:ℝ)^(U^e₀))
    (hentry : entry ≤ (2:ℝ)^(m^g)) (hd : d ≤ U^e₀)
    (build : ∀ u v : L ⊕ σ → Fin (2*r+1) → ℤ, (∀ i j, (u i j).natAbs < 2 ∧ (v i j).natAbs < 2) →
      let digit := fun i => gaussianDigit r (u i) (v i)
      W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I₀ → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
      ∃ (p : PairedIndex r d L → I → ℂ[X]) (e : PairedIndex r d L → ℕ)
        (degree : ∀ k i, (p k i).natDegree ≤ e k)
        (zero : ∀ k : Fin (2*r*d+1) × L, ∀ j, (p (.inl k) j).eval 0 =
          radixEval r digit (radixNode k.1) (T k.2 j))
        (conjugate : ∀ k : Fin (2*r*d+1) × L, ∀ j, (p (.inr k) j).eval 0 =
          star (radixEval r digit (radixNode k.1) (T k.2 j)))
        , ∀ b k, ∀ z : ℂ, z ≠ 0 →
          D * (log (φ b (fun j => ∏ i, (p k (coord (legs.symm j) i)).eval z)) / log 2) ≤ base),
    ∃ (support : J → Finset ℤ) (coeff : J → ℤ → ℤ),
      let rounded := fun j => dyadicTrunc (support j) (coeff j) m
      ‖Y - traceVector rounded‖ ≤ budget ∧
      (W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I₀ → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
        Nonempty (ModelData J rounded (value rounded) base overhead)) := by
  filter_upwards [many_arithmetic_scale scale hk e₀ g] with n solve
  intro m U r budget S A σ I J L Paths _ _ B _ _ _ _ _ E I₀ _ _ W Φ Z t s z left right l r₀
    d mass a T coord legs φ χ mult sumSites powSites D base overhead hD hb ho value hv Y entry hB hz hr
    hY rows count hentry hd build
  have hm : m ≤ r*d := by
    have hp : m ≤ r := Nat.le_self_pow (by omega : g+3 ≠ 0) _
    exact hp.trans (Nat.le_mul_of_pos_right _ (by unfold d; omega))
  refine solve W Φ Z t d z hm a T (pathEntry_degree t left right l r₀) coord legs φ χ mult sumSites
    powSites D base overhead hD hb ho value hv Y entry mass (by unfold mass; positivity)
    hB hz hr ?_ hY rows count hentry hd build
  intro x Q
  simp only [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  exact networkPolynomial_mass (t := t) (fun k => Sum.inl k)
    (fun k j i => Sum.inr (left k (x j) i)) (fun k j i => Sum.inr (right k (x j) i))
    (fun k j i h => Sum.inr (l k (x j) i h)) (fun k j i h => Sum.inr (r₀ k (x j) i h))

end Q484.JointCrystal
