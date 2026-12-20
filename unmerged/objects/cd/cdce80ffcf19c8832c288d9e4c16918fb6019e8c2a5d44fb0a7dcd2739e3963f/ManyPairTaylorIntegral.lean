import Q484.JointCrystal.ManyPairTaylorOrbit
namespace Q484.JointCrystal
open Q484.Scales Q484.CrystalFull Q484.Smooth MvPolynomial Filter
open scoped Classical
set_option maxHeartbeats 1200000
theorem manyPairTaylorIntegral {S L : Type} [Fintype S] [Field L] [NumberField L]
    (A₁ B₁ : Option S → Polynomial L) (u₁ : L) {seq deg : ℕ → ℕ}
    (scale : PaperScale seq deg) {a₀ : ℝ} (ha : 0 < a₀) (c₀ : ℕ) :
    ∀ᶠ t in atTop, let R := smoothR (seq t)
    ∀ {ι κ : Type} (f : ι → κ → MvPolynomial ((Option S × Fin 2) × Fin 3) L),
    let prec := precision a₀ (seq t) (deg t)
    let cost := prec * R ^ (c₀:ℝ)
    let H := ⌈prec * R ^ ((c₀:ℝ)+2)⌉₊
    ∀ (D₁ b₁ : ℕ), 0 < b₁ → (D₁:ℝ) ≤ cost → Real.log b₁ ≤ cost →
    (∀ v u, (f v u).totalDegree ≤ D₁) →
    (∀ v u, MvPolynomial.C (b₁:L) * f v u ∈ jetIntegral _ (integralClosure ℤ L).toSubring) →
    (∀ v u (ψ : L →+* ℂ), Real.log (max 1 (simplexMass (MvPolynomial.map ψ (f v u)))) ≤ cost) →
    let q₀ := fun v u => rename (manyPairJetRename S) (jetManyTransport Prod.fst A₁ B₁ (f v u) u₁ H)
    let M₀ := ⌈prec * R ^ ((c₀+2+1:ℕ):ℝ)⌉₊
    let degree := ((1+1) * (1+1+2) + 2) * (M₀+1)
    let bound := Real.exp (((↑(1+1:ℕ):ℝ) * (3 + Real.log 1) + 2) * M₀) * Real.exp (0 * prec) + 2
    let top := prec * R ^ ((c₀:ℝ)+4)
    ∃ den : ℕ, 0 < den ∧ Real.log den ≤ top ∧ (degree:ℝ) ≤ top ∧
    (∀ v u, MvPolynomial.C (den:L) * q₀ v u ∈ jetIntegral _ (integralClosure ℤ L).toSubring) ∧
    (∀ v u, (q₀ v u).totalDegree ≤ degree) ∧
    (∀ v u (ψ : L →+* ℂ) j, ‖ψ ((q₀ v u).coeff j)‖ ≤ bound) := by
  refine ((manyPairTaylorOrbit (S:=S) Prod.fst A₁ B₁ u₁ scale ha (c₀+2)).and
      ((smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 32))).mono fun t both => ?_
  intro R ι κ f prec cost H D₁ b₁ hb₁ hD₁ hlog hdeg hi hm q₀ M₀ degree bound top
  let T₁ := prec * R ^ (((c₀+2:ℕ)):ℝ)
  have ht₁ : 1 ≤ T₁ := both.1.1
  have hr₀ : 32 ≤ R := both.2
  have hr₁ : 1 ≤ R := by linarith only [hr₀]
  have hbnd : cost ≤ 2*T₁ := by
    have hprec : 0 ≤ prec := by unfold prec precision; positivity
    have he : cost ≤ T₁ := by
      apply mul_le_mul_of_nonneg_left _ hprec
      exact Real.rpow_le_rpow_of_exponent_le hr₁ (by push_cast; linarith only [])
    exact he.trans (by linarith only [ht₁])
  have hH : (H:ℝ) ≤ 2*T₁ := by
    change (⌈prec * R ^ ((c₀:ℝ)+2)⌉₊:ℝ) ≤ _
    have he : prec * R ^ ((c₀:ℝ)+2) = T₁ := by unfold T₁; simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [he]
    exact (Nat.ceil_lt_add_one (show 0 ≤ T₁ by linarith only [ht₁])).le.trans (by linarith only [ht₁])
  obtain ⟨den,hden,hprice,run⟩ := both.1.2 D₁ H b₁ hb₁ (hD₁.trans hbnd) hH (hlog.trans hbnd)
  have result := fun v u => run (RingHom.id L) (f v u) (hdeg v u) (hi v u) (fun ψ => (hm v u ψ).trans hbnd)
  simp only [Polynomial.map_id, RingHom.id_apply] at result
  let U := prec * R ^ ((c₀+2+1:ℕ):ℝ)
  have hr : 0 < R := by linarith only [hr₁]
  have hU : 1 ≤ U := by
    unfold U
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_add hr, Real.rpow_one, ← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le ht₁ hr₁
  have htop : top = U * R := by
    unfold top U
    rw [show (c₀:ℝ)+4 = ((c₀+2+1:ℕ):ℝ)+1 by push_cast; ring, Real.rpow_add hr, Real.rpow_one, ← mul_assoc]
  have hc : (M₀:ℝ) < U+1 := Nat.ceil_lt_add_one (by linarith only [hU] : 0 ≤ U)
  have hdeg' : (degree:ℝ) ≤ top := by
    unfold degree
    push_cast
    rw [htop]
    nlinarith only [hc,hU,hr₀]
  have hprice' : Real.log den ≤ top := by
    apply hprice.trans
    rw [htop]
    nlinarith only [hc,hU,hr₀]
  exact ⟨den,hden,hprice',hdeg',fun v u => (result v u).2.1,fun v u => (result v u).1, fun v u => (result v u).2.2.2⟩
#print axioms manyPairTaylorIntegral
end Q484.JointCrystal
