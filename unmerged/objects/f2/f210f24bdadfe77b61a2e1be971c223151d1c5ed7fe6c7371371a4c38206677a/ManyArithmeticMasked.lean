import Q484.Criterion.PrescribedDigits
import Q484.Spectral.MaskedGauge
import Q484.JointCrystal.ManyArithmeticEvaluation
import Q484.JointCrystal.ManyArithmeticGauge
namespace Q484.JointCrystal
open Q484.Smooth Q484.Tensor Q484.Quant Q484.Scales Filter Q484.Readout Q484.Spectral Q484.Criterion Polynomial Real

set_option maxHeartbeats 4000000 in
theorem many_arithmetic_masked {m₀ D₀ : ℕ → ℕ} (scale : PaperScale m₀ D₀) {k : ℕ} (hk : 0 < k)
    (e₀ g : ℕ) :
    ∀ᶠ n in atTop, let m := m₀ n; let U := auxU k m; let r := m^(g+3)
    let budget := (2:ℝ)^(-((U:ℝ)^390))
    ∀ {A σ Rows Cols Paths ι K F V G E₁ : Type} [Fintype Paths] [Fintype ι] [DecidableEq ι]
      [Fintype Rows] [Fintype Cols] [Fintype G] [Nonempty G] [Nonempty A]
      [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F] [FiniteDimensional K F] [Algebra K ℂ]
      [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
      (ii : K) (hi : ii^2 = -1) [DecidablePred (pairedProlongation (F := F) K)]
      (places : Finset V) [Nonempty ↥places] (t s bits width : ℕ)
      (read : Rows → Cols → E₁ →L[ℂ] ℂ) (samples : V → G → (F →ₐ[ℚ] ℂ) → E₁)
      (lift : V → G → F)
      (conj : ∀ v ∈ places, ∀ i (φ : F →ₐ[K] ℂ) a b,
        read a b (samples v i (conjEmbedding (φ.restrictScalars ℚ))) =
          star (read a b (samples v i (φ.restrictScalars ℚ)))),
    let L := ↥places × G × (F →ₐ[K] ℂ)
    let J := (Fin t → Rows) × (Fin t → Cols)
    let I := Rows × Cols
    let weight := fun k : L => k.2.2 (lift k.1.val k.2.1)
    let coord := fun j : J => fun i => (j.1 i,j.2 i)
    let Y := ∑ v ∈ places, ∑ i, ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) K),
      τ (lift v i) • sampleTensorFrob read t (samples v i τ)
    ∀ (z₀ : σ → ℂ) (left right : L → I → Paths → σ) (l r₀ : L → I → Paths → Fin s → σ)
      (he : ∀ k : L, ∀ j : I, (∑ p, z₀ (left k j p) * z₀ (right k j p) *
        ∏ i, z₀ (l k j p i) * z₀ (r₀ k j p i)) =
        read j.1 j.2 (samples k.1.val k.2.1 (k.2.2.restrictScalars ℚ)))
      {E I₀ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (Z : I₀ → E),
    let z := Sum.elim weight z₀
    let d := 1 + t * (2 + 2*s)
    let mass := (Fintype.card L : ℝ) * (Fintype.card Paths : ℝ)^t

    let T := pathEntry left right l r₀
    let B := siteBasis bits width t
    ∀ (legs : J ≃ (∀ i, B i))
    (φ : A → ((∀ i, B i) → ℂ) → ℝ)
    (χ : A → ∀ n : ℕ, ((∀ i, Fin n → B i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (sumSites : ∀ b, SiteSum B (PairedIndex r d L) (φ b))
    (powSites : ∀ b (n k : ℕ), SiteSum (fun i => Fin n → B i) (Fin (n*k+1)) (χ b n))
    (D base overhead : ℝ) (hD : 0 < D) (hb : 0 ≤ base)
    (ho : D * (log (Fintype.card (PairedIndex r d L)) / log 2) ≤ overhead)
    (value : (J → ℝ) → ℝ)
    (hv : ∀ z, value z = ⨆ b, D * (log (φ b (fun j => (z (legs.symm j) : ℂ))) / log 2))
    (entry : ℝ)
    (hB : 1 ≤ entry) (hz : ∀ i, ‖z i‖ + 2 / (2:ℝ)^r ≤ entry) (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (rows : Real.sqrt (Fintype.card J) ≤ (2:ℝ)^(U^e₀)) (count : mass ≤ (2:ℝ)^(U^e₀))
    (hentry : entry ≤ (2:ℝ)^(m^g)) (hd : d ≤ U^e₀)
    (hn : ∀ b x, 0 ≤ φ b x)
    (mask : σ → Option Bool) (fixed : ∀ i b, mask i = some b → z₀ i = if b then 1 else 0)
    (build : W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I₀ → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
      ∀ b k (f : MvPolynomial (L ⊕ σ) ℤ →+* ℂ),
      (∀ i c, mask i = some c → f (MvPolynomial.X (.inr i)) = if c then 1 else 0) →
      ∃ M : (Fin bits → Fin 2) → ℕ → Matrix ι ι ℂ,
      ∃ R : Matrix ι (EndIndex bits width) ℂ, ∃ L₁ : Matrix (EndIndex bits width) ι ℂ,
      (∀ y i, f (T k (coord (legs.symm y) i)) =
        (L₁ * gaugeProduct (M (fun j => y (.inr j) i)) bits * R)
          (y (.inl 1) i) (y (.inl 0) i)) ∧
      φ b (chainOutput M R L₁) ≤ exp (base * log 2 / D)),
    ∃ (support : J → Finset ℤ) (coeff : J → ℤ → ℤ),
      let rounded := fun j => dyadicTrunc (support j) (coeff j) m
      ‖Y - traceVector rounded‖ ≤ budget ∧
      (W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I₀ → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
        Nonempty (ModelData J rounded (value rounded) base overhead)) := by
  filter_upwards [disc_tail_polynomial scale hk e₀ g 390] with n solve
  intro m U r budget A σ Rows Cols Paths ι K F V G E₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ii hi _ places _ t s bits width read samples lift conj L J I weight coord Y
    z₀ left right l r₀ he E I₀ _ _ W Φ Z z d mass T B legs φ χ mult sumSites powSites
    D base overhead hD hb ho value hv entry hB hz hr rows count hentry hd hn mask fixed build
  letI : Nonempty (F →ₐ[K] ℂ) := ⟨IsAlgClosed.lift⟩
  letI : Nonempty L := by unfold L; infer_instance
  let prescribed : L ⊕ σ → Option Bool := Sum.elim (fun _ => none) mask
  obtain ⟨u,v,hu,herr,hcoeff,hmask⟩ := networkDigitsWithMask r z prescribed hr
    (by rintro (i|i) b hi₀; · simp [prescribed] at hi₀
        exact fixed i b hi₀)
  have hm : m ≤ r*d := (Nat.le_self_pow (by omega : g+3 ≠ 0) m).trans
    (Nat.le_mul_of_pos_right _ (by unfold d; omega))
  have hmass (x : Fin t → I) :
      let Q := networkPower t (pathWeight σ) T x
      (∑ e ∈ Q.support, |(Q.coeff e : ℝ)|) ≤ mass :=
    networkPolynomial_mass (t := t) (fun k => Sum.inl k)
      (fun k j i => Sum.inr (left k (x j) i)) (fun k j i => Sum.inr (right k (x j) i))
      (fun k j i h => Sum.inr (l k (x j) i h)) (fun k j i h => Sum.inr (r₀ k (x j) i h))
  have hdegree := pathEntry_degree t left right l r₀
  have bound := solve _ _ _ _ (Real.sqrt_nonneg _) rows (by unfold mass; positivity)
    count (zero_le_one.trans hB) hentry hd
  refine many_arithmetic_build W Φ Z t d r m u v hm (pathWeight σ) T hdegree coord legs φ χ
    mult sumSites powSites D base overhead hD hb ho value hv Y _ _ budget
    (by unfold mass; positivity) bound ?_ ?_ ?_
  · have hY := many_arithmetic_evaluation ii hi places t s read samples lift conj z₀ left right l r₀ he
    change Y = _ at hY
    rw [hY]
    refine pairedSampleError (fun j => MvPolynomial.eval₂ (Int.castRingHom ℂ) z
      (networkPower t (pathWeight σ) T (coord j)))
      (fun j => radixEval r (fun i => gaussianDigit r (u i) (v i)) 2
        (networkPower t (pathWeight σ) T (coord j))) ?_
    intro j
    refine (networkSensitivity t d r u v (pathWeight σ) T (coord j) z entry (2/(2:ℝ)^r) hB
      (by positivity) hz ?_ (hdegree _)).trans ?_
    · intro i
      simpa only [radixEval, MvPolynomial.eval₂Hom_X'] using herr i
    · apply mul_le_mul_of_nonneg_right _ (by have := zero_le_one.trans hB; positivity)
      simpa only [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] using hmass (coord j)
  · intro j
    exact shiftedNetwork_mass _ d r (fun i => gaussianDigit r (u i) (v i)) (hdegree (coord j))
      (hmass (coord j)) (fun i => gaussianDigit_natDegree_le r (u i) (v i)) hcoeff
  · intro proper y hy hΦ near
    let f := fun k : Fin (2*r*d+1) => radixEval r (fun i => gaussianDigit r (u i) (v i)) (radixNode k)
    obtain ⟨p,e,hp,hz₀,hstar,main⟩ := pathGauge_degenerate (ι := ι) D base hD hb φ hn
      (fun y => coord (legs.symm y)) (fun k : Fin (2*r*d+1) × L => fun j => f k.1 (T k.2 j))
      (by
        intro b k
        cases k with
        | inl k => exact build proper y hy hΦ near b k.2 (f k.1)
            (fun i c h => hmask (.inr i) c h _ (radixNode_ne k.1))
        | inr k =>
          refine build proper y hy hΦ near b k.2 ((starRingEnd ℂ).comp (f k.1)) ?_
          intro i c h
          have hval : f k.1 (MvPolynomial.X (.inr i)) = if c then 1 else 0 :=
            hmask (.inr i) c h _ (radixNode_ne k.1)
          rw [RingHom.comp_apply,hval]
          cases c <;> simp)
    exact ⟨p,e,hp,hz₀,hstar,main⟩

end Q484.JointCrystal
