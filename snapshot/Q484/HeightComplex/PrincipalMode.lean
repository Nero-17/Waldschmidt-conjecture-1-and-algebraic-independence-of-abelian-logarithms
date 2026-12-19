import Q484.HeightComplex.ChartScaled
import Q484.HeightComplex.PrincipalFW
import Q484.HeightComplex.FactorModePeriod
import Q484.HeightComplex.ChartSigma

noncomputable section
namespace Q484.Height.FW
open ComplexFactor MarkedProjection Q484.CompareFull Filter Topology
set_option maxHeartbeats 1000000

variable {I : Type} {K : I → Type} [∀ i, Fintype (K i)]
    (E : EllipticChart K) (i : I) {P : Periods} {S : Finset ℂ}

def factor (A B : ℂ) (h : K i → ℤ) (z : ℂ) : ℂ :=
  elliptic A B h (E.q i) (E.sigmaRatio i z) z (E.ζ z)

theorem ratio_ne {z : ℂ} (hz : E.S z ≠ 0) (j : K i) (hj : E.S (z + E.q i j) ≠ 0) :
    E.sigmaRatio i z j ≠ 0 :=
  div_ne_zero (mul_ne_zero (E.hs i j) hj) (mul_ne_zero hz (E.hq i j))

theorem factor_regular (A B : ℂ) (h : K i → ℤ) (z : ℂ)
    (hz : E.S z ≠ 0) (hq : ∀ j, E.S (z + E.q i j) ≠ 0) :
    AnalyticAt ℂ (factor E i A B h) z := by
  classical
  have hζ : AnalyticAt ℂ E.ζ z := by
    have hζ' : DifferentiableOn ℂ E.ζ {u | E.S u ≠ 0} :=
      fun u hu => (E.hζ u hu).differentiableAt.differentiableWithinAt
    exact hζ'.analyticAt (E.hd.continuous.continuousAt.eventually_ne hz)
  have ha (j : K i) : AnalyticAt ℂ (fun u => E.sigmaRatio i u j) z := by
    have hd : Differentiable ℂ (fun u => E.S (u + E.q i j)) :=
      E.hd.comp (differentiable_id.add (differentiable_const _))
    exact (analyticAt_const.mul (hd.analyticAt z)).div
      ((E.hd.analyticAt z).mul analyticAt_const) (mul_ne_zero hz (E.hq i j))
  have hp (j : K i) (n : ℤ) :
      AnalyticAt ℂ (fun u => E.sigmaRatio i u j ^ n) z := by
    cases n with
    | ofNat n => simpa using! (ha j).pow n
    | negSucc n =>
      simp only [zpow_negSucc]
      exact ((ha j).pow _).inv (pow_ne_zero _ (ratio_ne E i hz j (hq j)))
  have hprod (s : Finset (K i)) :
      AnalyticAt ℂ (fun u => ∏ j ∈ s, E.sigmaRatio i u j ^ (-h j)) z := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact analyticAt_const
    | @insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      exact (hp j _).mul ih
  have he : AnalyticAt ℂ (fun u => A*u + adjustedB B h (E.q i)*E.ζ u) z :=
    (analyticAt_const.mul analyticAt_id).add (analyticAt_const.mul hζ)
  exact ((Complex.differentiable_exp.analyticAt _).comp he).mul (hprod Finset.univ)

theorem factor_period {Λ η : ℤ × ℤ →+ ℂ} (hs : SigmaPeriods E.S Λ η)
    (A B : ℂ) (h : K i → ℤ) (k : ℤ × ℤ) (z : ℂ)
    (hz : E.S z ≠ 0) (hq : ∀ j, E.S (z + E.q i j) ≠ 0)
    (hp : Complex.exp (A * Λ k + B * η k) = 1) :
    factor E i A B h (z + Λ k) = factor E i A B h z := by
  obtain ⟨c,hc,hc'⟩ := hs.shift k
  have hn : E.S (z + Λ k) ≠ 0 := by
    rw [hc']
    exact mul_ne_zero (mul_ne_zero hc (Complex.exp_ne_zero _)) hz
  have hζ : E.ζ (z + Λ k) = E.ζ z + η k := by
    have left := (hs.diff (z + Λ k)).hasDerivAt.comp z ((hasDerivAt_id' z).add_const (Λ k))
    have right := ((((hasDerivAt_id' z).const_mul (η k)).cexp).const_mul c).mul
      (hs.diff z).hasDerivAt
    change HasDerivAt (fun x => E.S (x + Λ k)) _ z at left
    rw [show (fun x => E.S (x + Λ k)) = _ from funext hc'] at left
    have e := left.unique right
    simp only [mul_one] at e
    rw [← E.hlog _ hn, ← E.hlog _ hz, e, hc']
    have hne := Complex.exp_ne_zero (η k * z)
    field_simp
    ring
  unfold factor
  rw [hζ]
  exact elliptic_period hs (E.s i) (E.q i) A B h z (E.ζ z) k
    (fun j => ratio_ne E i hz j (hq j)) hp

theorem off_sigma (hzero : ∀ z, E.S z = 0 → ∃ k, z = period P k)
    (h₀ : 0 ∈ S) (hm : ∀ j, -E.q i j ∈ S) (z : ℂ)
    (hz : ∀ u ∈ S, ∀ k, z - u ≠ period P k) :
    E.S z ≠ 0 ∧ ∀ j, E.S (z + E.q i j) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := hzero _ h
    exact hz 0 h₀ k (by rwa [sub_zero])
  · intro j h
    obtain ⟨k,hk⟩ := hzero _ h
    exact hz _ (hm j) k (by rwa [sub_neg_eq_add])

theorem mode_periodic {d m : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (w : BoundedFrequency d m) (e : AnalyticIndex K ≃ Fin d)
    (hM : IsUnit M.det) (Λ η : ℤ × ℤ →+ ℂ) (hs : SigmaPeriods E.S Λ η)
    (hc : ∀ (r : Fin 2) (j : Fin d),
      M j (e (some (.inl (i,r)))) =
        (if j = e (some (.inl (i,0))) then Λ (if r = 0 then (1,0) else (0,1)) else 0) +
        (if j = e (some (.inl (i,1))) then η (if r = 0 then (1,0) else (0,1)) else 0))
    (k : ℤ × ℤ) (z : ℂ) (hz : E.S z ≠ 0) (hq : ∀ j, E.S (z + E.q i j) ≠ 0) :
    let L := factor E i (modeA M w e i) (modeB M w e i) (modeH w e i)
    L (z + Λ k) = L z :=
  factor_period E i hs _ _ _ k z hz hq (mode_period_all M w e hM i Λ η hc k)

end Q484.Height.FW
