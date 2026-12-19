import Q484.CrystalFull.TransportTaylorActual39
import Q484.Unnumbered.OrdinaryJoin23

namespace Q484.Unnumbered
open Matrix MvPolynomial Q484.Crystal

/-- One linear Frobenius relation on W fixes both conjugates and the exponent f. -/
theorem ordinaryActual23 {R K k : Type*} [CommRing R] [Field K] [Field k] [Algebra k K]
    {p f m : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A B W : WeierstrassCurve.Affine R} [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
    (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (l : TraceFrobRelated p (f*m) A W) (j : TraceFrobRelated p (f*m) B W)
    (w : TraceFrobRelated p f W W) (S : Matrix (Fin 2) (Fin 2) K) (u v : K)
    (hl : IsUnit ((l.matrix hv).map ι)) (hs : IsUnit S)
    (ht : IsUnit ((w.matrix hv).map ι))
    (h : (l.matrix hv).map ι * traceGauge (-u) * S⁻¹ =
      (j.matrix hv).map ι * traceGauge (-v))
    (c : K) (T : Matrix (Fin 2) (Fin 2) K) (detBp : (S⁻¹).det = 1) :
    let G := (w.matrix hv).map ι
    let P₀ := (G⁻¹)^m * ((l.matrix hv).map ι * traceGauge (-u))
    let P := (G⁻¹)^m * ((j.matrix hv).map ι * traceGauge (-v))
    let Bp := S⁻¹
    let C := P₀⁻¹ * G * P₀
    let F := P⁻¹ * G * P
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
  intro G P₀ P Bp C F b distinct cm commute det slope normalized add zero weighted
  have transport : C * Bp = Bp * F :=
    Q484.Crystal.transportTaylorActual39 hv ι l j w S u v hl hs ht h
  exact ordinaryJoin23 (k := k) c Bp C F T detBp transport b distinct cm commute
    (p : K) f det slope normalized add zero weighted

#print axioms ordinaryActual23
end Q484.Unnumbered