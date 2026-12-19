import Q484.JointCrystal.PairRealRetainedN7

namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.Smooth Q484.Arch Q484.Mixed Q484.Corners Q484.Upper Q484.Quant Q484.Crystal Q484.General Q484.Stopping
open Q484.CompareFull
open scoped Classical
set_option maxHeartbeats 1800000

theorem pairRealJetBall23 {S L F : Type} [Fintype S] [DecidableEq S]
    [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]
    {d m J cut H b D w k : ℕ} {η rad δ C : ℝ} {Ω : Set (Fin d → ℝ)}
    (τ : F →ₐ[ℚ] ℂ)
    (A : FrameForms (fun _ : Option S × Fin 2 => Empty) d)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (M : Matrix (Fin d) (Fin d) ℂ)
    (q : BoundedFrequency d m → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L)
    (hD : ∀ u, (q u).totalDegree ≤ D)
    (balls : generatorBalls (A.manyChart E) Ω η rad ((2:ℝ)^w))
    (mass : ∀ u, (∑ j ∈ (q u).support, ‖τ (algebraMap L F ((q u).coeff j))‖) ≤ (2:ℝ)^k)
    (budget : k + w * D ≤ H)
    (hrad : 0 < rad) (hr : rad ≤ η) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (hl : 0 < cut) (ha : 1 ≤ C) (window : 24 * ((b:ℝ) / rad) ≤ cut)
    (cost : (2:ℝ)^H * (C * (2 * cut))^J * (4 * (cut:ℝ) + 1)^d ≤ 2^b)
    (hd : J + d < b) (hC : 2 * Real.pi ≤ C)
    (hdir : ∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ C) :
    ∀ (g : F ≃ₐ[L] F) u, retainedJets Ω η cut H b J (symbolDirections M)
      (conjugatePolynomial ((orbitEmbedding τ g).toRingHom.comp (algebraMap L F))
        (q u) (A.manyChart E)) := by
  intro g u
  have hφ : (orbitEmbedding τ g).toRingHom.comp (algebraMap L F) =
      τ.toRingHom.comp (algebraMap L F) := RingHom.ext fun z => congrArg τ (g.commutes z)
  rw [hφ]
  have hc : 8 * ((b:ℝ) / rad + 2 * b / η) ≤ cut := by
    rw [mul_div_assoc]
    linarith only [window, div_le_div_of_nonneg_left (Nat.cast_nonneg b) hrad hr]
  have hm : (∑ j ∈ (q u).support, ‖τ (algebraMap L F ((q u).coeff j))‖) *
      ((2:ℝ)^w)^D ≤ (2:ℝ)^H := by
    refine (mul_le_mul_of_nonneg_right (mass u) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) budget
  exact polynomial_truncation (τ.toRingHom.comp (algebraMap L F)) (q u) (A.manyChart E)
    (hD u) (one_le_pow₀ (by norm_num)) balls hm (hrad.trans_le hr) hrad hδ hu hl ha hc
    cost le_rfl hd (symbolDirections M) hC hdir

#print axioms pairRealJetBall23
end Q484.JointCrystal
