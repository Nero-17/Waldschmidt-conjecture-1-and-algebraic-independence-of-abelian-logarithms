import Q484.CrystalFull.TransportArrowTaylor36
import Q484.Unnumbered.OrdinaryJoin23

namespace Q484.Unnumbered
open Matrix MvPolynomial Filter Q484.Crystal

/-- One comparison L at both ends of the linear Frobenius arrow.
X and Y represent the same f-fold arrow in the two integral frames. -/
theorem ordinaryTaylor23 {R K k : Type*} [CommRing R] [Field K] [Field k] [Algebra k K]
    {p f : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A B W : WeierstrassCurve.Affine R}
    [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
    (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (X Y : Matrix (Fin 2) (Fin 2) R) (L : Matrix (Fin 2) (Fin 2) K)
    (u v : K) (hs : IsUnit L)
    (src : ∀ᶠ m : ℕ in atTop, ∃ l : TraceFrobRelated p (f*m) A W,
      ∃ j : TraceFrobRelated p (f*m) B W, IsUnit ((l.matrix hv).map ι) ∧
      (l.matrix hv).map ι * traceGauge (-u) * L⁻¹ = (j.matrix hv).map ι * traceGauge (-v))
    (sq : ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, ∃ U,
      TransportArrowLevel p (f*m) A A W W X n U ∧ TransportArrowLevel p (f*m) B B W W Y n U)
    (c : K) (T : Matrix (Fin 2) (Fin 2) K) (detBp : (L⁻¹).det = 1) :
    let Bp := L⁻¹
    let C := traceGauge u * X.map ι * traceGauge (-u)
    let F := traceGauge v * Y.map ι * traceGauge (-v)
    ∀
    (b : Fin 2 → K) (distinct : Function.Injective b)
    (cm : !![1,0;c,1] * T = diagonal b * !![1,0;c,1]) (commute : C * T = T * C)
    (det : C.det = (p : K) ^ f)
    (slope : K → ℝ) (normalized : slope ((p : K) ^ f) = 1)
    (add : slope (C 0 0 * C 1 1) = slope (C 0 0) + slope (C 1 1))
    (zero : slope (C 1 1) = 0)
    (weighted : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous ordinaryWeight q w →
      q ≠ 0 → aeval (fun s => (!![1,0;c,1] * Bp) s.1 s.2) q ≠ 0),
    let R := !![1,0;c,1] * Bp
    (∀ i j, R i j ≠ 0) ∧
    AlgebraicIndependent k (fun i => R i 0 / R i 1) ∧
    (∀ i, (R i) ᵥ* F = C i i • R i) ∧
    (∀ (x : Fin 2 → K) (t : K), x ≠ 0 → x ᵥ* F = t • x →
      ∃ i, t = C i i ∧ ∃ d : K, x = d • R i) ∧
    (∀ (x : Fin 2 → K) (t : K), x ≠ 0 → x ᵥ* F = t • x → slope t = 0 →
      t = C 1 1 ∧ ∃ d : K, d ≠ 0 ∧ x = d • R 1 ∧
        (∀ j, x j ≠ 0) ∧ x 0 / x 1 = R 1 0 / R 1 1) := by
  intro Bp C F b distinct cm commute det slope normalized add zero weighted
  have transport : C * Bp = Bp * F :=
    Q484.Crystal.transport_arrow_taylor36 (r := f) hv ι X Y L u v u v hs src src sq
  exact ordinaryJoin23 (k := k) c Bp C F T detBp transport b distinct cm commute
    (p : K) f det slope normalized add zero weighted

#print axioms ordinaryTaylor23
end Q484.Unnumbered