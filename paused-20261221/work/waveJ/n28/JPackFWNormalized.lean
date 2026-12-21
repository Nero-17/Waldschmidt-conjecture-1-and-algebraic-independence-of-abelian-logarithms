import JPackFWColumn
namespace Q484.Unnumbered
open Matrix MvPolynomial Q484.Crystal

theorem ordinaryFWActualMohajer {R K k σ : Type*} [CommRing R] [Field K] [Field k] [Algebra k K] [CharZero k] [CharZero K]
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
    (x : σ → K) (wt : σ → ℕ × ℕ) (e : Fin 2 × Fin 2 ↪ σ)
    (hw : wt ∘ e = ordinaryWeight)
    (cols : ∀ i j, x (e (i,j)) =
      (!![1,0;c,1] *ᵥ (Bp *ᵥ Pi.single j 1)) i)
    (fw : ∀ (q : MvPolynomial σ k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous wt q w →
      q ≠ 0 → aeval x q ≠ 0),
    ∀ α value : K, slope α = 0 →
      F *ᵥ ![-(value / 12),-1] = α • ![-(value / 12),-1] →
      12 * ((!![1,0;c,1] * Bp) 0 0 / (!![1,0;c,1] * Bp) 0 1) * value = -144 ∧
      Transcendental ℚ value := by
  intro G P₀ P Bp C F b distinct cm commute det slope normalized add zero x wt e hw cols fw
  have weighted : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous ordinaryWeight q w →
      q ≠ 0 → aeval (fun s => (!![1,0;c,1] * Bp) s.1 s.2) q ≠ 0 := by
    classical
    intro q d w hd hq hwt hn
    have hw' : IsWeightedHomogeneous wt (rename e q) w := by
      intro m hm
      have hm' := mem_support_iff.mpr hm
      rw [support_rename_of_injective e.injective] at hm'
      obtain ⟨n, hn', rfl⟩ := Finset.mem_image.mp hm'
      rw [← hwt (mem_support_iff.mp hn'), ← hw]
      unfold Finsupp.weight
      simp
    have ht := fw (rename e q) d w hd hq.rename_isHomogeneous hw'
      (fun hz => hn ((rename_eq_zero_iff_of_injective q e.injective).mp hz))
    have he : x ∘ e = fun s => (!![1,0;c,1] * Bp) s.1 s.2 := by
      funext s
      rcases s with ⟨i,j⟩
      rw [Function.comp_apply, cols, Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [aeval_rename, he] at ht
    exact ht
  obtain ⟨nz,hi,eig,_,_⟩ := ordinaryActual23 (k := k) hv ι l j w S u v hl hs ht h c T detBp
    b distinct cm commute det slope normalized add zero weighted
  intro α value hα hcol
  have basis : IsUnit (!![1,0;c,1] : Matrix (Fin 2) (Fin 2) K) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_fin_two]
  obtain ⟨a,ha⟩ := ordinaryCommute23 _ C T basis b distinct cm commute
  have h01 : C 0 1 = 0 := by
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) ha
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] using he
  have hd : C 0 0 * C 1 1 = (p : K)^f := by
    simpa [Matrix.det_fin_two,h01] using det
  have hne : C 0 0 ≠ α := by
    intro hsame
    rw [hd,normalized,zero,hsame,hα] at add
    norm_num at add
  have hiq := hi.restrictScalars (algebraMap ℚ k).injective
  exact mohajer_column_of_other_row F _ (C 0 0) α value (eig 0) hcol hne
    (nz 0 1) (hiq.transcendental 0)

end Q484.Unnumbered
