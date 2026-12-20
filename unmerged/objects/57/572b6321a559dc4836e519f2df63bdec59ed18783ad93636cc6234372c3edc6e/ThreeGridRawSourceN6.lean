import Q484.MixedSlots.ThreeGridRegularCloseN6
namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency true






open MvPolynomial Q484.Local
open Filter Topology Matrix

open Q484.Height Q484.JointCrystal Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
open scoped PeriodPair

variable {d N J m L H bits R k sz : ℕ} [NeZero N] {F K Vars ι W : Type}
    [Field F] [Field K] [Algebra K F] [Fintype Vars] [Fintype ι] [Algebra K ℂ]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem threeGridRawSourceN6
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (σ : F →ₐ[K] ℂ) (pp : ι → PeriodPair) (coords : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (regular : (Fin d → Fin N) → Prop) (z w : ι → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (base : threeGridPhysicalRegularN6 (Vars := Vars) (J := J) (m := m) (L := L)
      (H := H) (bits := bits) (R := R) (Equiv.refl G) (Equiv.refl G) U σ pp coords regular z w)
    (tangent : Matrix (Fin d) (Fin d) ℂ) (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars K))
    (htan : tangent.det ≠ 0)
    (hdet : ∀ x, (matrix.map (eval₂Hom (algebraMap K ℂ) x)).det = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (r₁ r₂ : ι → Fin d → MvPolynomial Vars K) (g₂ : ι → K)
    (q : W → MvPolynomial (Vars ⊕ (ι × Fin 3)) K)
    (hg₂ : ∀ i, algebraMap K ℂ (g₂ i) = (pp i).g₂ / 2)
    (cut : Finset G) (ht : cut.card * R^40 ≤ Fintype.card G)
    {Ω : Set (Fin d → ℝ)} {η scale E₀ accuracy C₁ : ℝ}
    {D B : ℕ} {ρ δ radius C₀ : ℝ}
    (hw : 1 ≤ radius) (hz : generatorBalls (threeGridManyVectorN6 pp z w) Ω η ρ radius)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (ha : 1 ≤ C₀) (hcut : 8 * ((bits : ℝ) / ρ + 2 * bits / η) ≤ L)
    (cost : (2 : ℝ) ^ H * (C₀ * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hB : B ≤ bits) (hd : J + d < bits) (hK : 2 * Real.pi ≤ C₀)
    (hm₃ : 3 ≤ m) (hN : N = m^k) (hJ : J ≤ m^2)
    (hbits : Real.logb 2 (m:ℝ) * ((2*d+k*d : ℕ):ℝ) + scale*(Q484.Scales.smoothR m)^(max (E₀+3) accuracy + 4) ≤ bits)
    (hmain : Real.logb 2 (m:ℝ)*((3*d : ℕ):ℝ) + H ≤ scale*(Q484.Scales.smoothR m)^C₁)
    (htube : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (residuePoint x.toAdd)) Ωᶜ)
    (data : ∀ (i : Vars → Fin sz),
      let x := fun a => ((i a).val : ℤ)
      let ev := eval₂Hom (algebraMap K ℂ) (fun a => (x a : ℂ))
      let M := (tangent * matrix.map ev)ᵀ
      (∀ i l, z i (symbolDirections M l) = ev (r₁ i l)) ∧
      (∀ i l, w i (symbolDirections M l) = ev (r₂ i l)) ∧
      (∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ C₀) ∧
      ∀ t (φ : F →ₐ[K] ℂ), let p := threeGridManySpecializeN6 F x (q t); p.totalDegree ≤ D ∧ (∑ j ∈ p.support, ‖φ (p.coeff j)‖) * radius ^ D ≤ (2 : ℝ) ^ H) :
    ∃ values : G → ι × Fin 3 → F,
    let raw := fun t => productJet J (fun y a => MvPolynomial.map (eval₂Hom (algebraMap K F) (values y))
      (threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q t) a))
    ∀ φ : F →ₐ[K] ℂ, ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
    ∀ (i : Vars → Fin sz) (t : W),
    let x := fun a => ((i a).val : ℤ)
    let M := (tangent * matrix.map (eval₂Hom (algebraMap K ℂ) (fun a => (x a : ℂ))))ᵀ
    let left := (raw t).map (eval (fun a => (x a : F)))
    let basis := signedColumns J (fun x : (Multiplicative (Fin d → ZMod N)) => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix (JetIndex d J × (Fin d → Fin N)) (JetIndex d J × Multiplicative (Fin d → ZMod N)) ℂ) (err : Matrix (JetIndex d J × Multiplicative (Fin d → ZMod N)) (JetIndex d J × Multiplicative (Fin d → ZMod N)) ℂ) (B Z : Matrix (JetIndex d J × (Fin d → Fin N)) (JetIndex d J × (Fin d → Fin N)) ℂ),
      inv * basis = 1 ∧ inv * (left.map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card (JetIndex d J × Multiplicative (Fin d → ZMod N)) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(scale*(Q484.Scales.smoothR m)^(max (E₀+3) accuracy + 4))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ (2:ℝ)^(scale*(Q484.Scales.smoothR m)^C₁) := by
  obtain ⟨values,c,hc,all⟩ := base
  refine ⟨values,?_⟩
  intro raw φ
  obtain ⟨g,γ,hγ,hU,box⟩ := all φ
  refine ⟨g,?_⟩
  intro i t x M left
  obtain ⟨h₁,h₂,hdir,bounds⟩ := data i
  obtain ⟨hdeg,hcoeff⟩ := bounds t φ
  have hm0 : M.det ≠ 0 := by
    unfold M
    rw [Matrix.det_transpose, Matrix.det_mul, hdet, mul_one]
    exact htan
  exact box tangent matrix x M⁻¹ (Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hm0))
    hl hr hn hm r₁ r₂ g₂ (q t) h₁ h₂ hg₂ cut ht hdeg hw hz hcoeff hη hρ hδ hu ha hcut cost hB hd hK
    hdir hm₃ hN hJ hbits hmain htube
#print axioms threeGridRawSourceN6
end Q484.ChartPhysical
