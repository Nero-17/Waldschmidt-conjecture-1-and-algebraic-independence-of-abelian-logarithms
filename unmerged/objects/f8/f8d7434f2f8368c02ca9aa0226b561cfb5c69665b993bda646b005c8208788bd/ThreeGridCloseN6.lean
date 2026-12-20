import Q484.Scales.PaperDefs
import Q484.MixedSlots.ThreeGridBetaBoxN6
import Q484.MixedSlots.ThreeGridRetainedN6
namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
variable {d N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)
local notation "Y" => JetIndex d J × A

open MvPolynomial Q484.Local
open Filter Topology Matrix

open Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
open scoped PeriodPair
private theorem closePowN6 {v t a : ℝ} {b : ℕ} (hv : 0 ≤ v)
    (hv' : v ≤ 2 ^ a) (hb : a + t ≤ b) :
    v * (1/2:ℝ)^b ≤ (2:ℝ)^(-t) := by
  rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_right hv' (by positivity)).trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem threeGridCloseN6 {K Ext Vars ι : Type} [Field K] [Field Ext] [Algebra K Ext]
    [DecidableEq Ext] [Algebra Ext ℂ] [Algebra K F] [Algebra F Ext] [IsScalarTower K F Ext]
    [Normal K F] [Algebra K ℂ]
    (E : ι → WeierstrassCurve.Affine K)
    (card : ∀ i, Nat.card {P : Point ((E i).baseChange Ext) // N • P = 0} = N^2)
    (a : ∀ i, Point ((E i).baseChange Ext) → Bool → F)
    (ha : ∀ i P, N • P = 0 → ∀ b, algebraMap F Ext (a i P b) = affineCoords _ P b)
    (good : A → Prop) (T : ∀ y : A, ∀ i, Point ((E i).baseChange Ext))
    (ht : ∀ y, good y → ∀ i, N • T y i = 0)
    (nt : ∀ y, good y → ∀ i, T y i ≠ 0)
    (e : G ≃ A) (s : Equiv.Perm A)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (regular : (Fin d → Fin N) → Prop)
    (preserve : ∀ γ : F ≃ₐ[K] F, ∀ y, good y ↔
      regular (residuePoint ((e.trans s).symm (threeGridAction (e.trans s) (U γ) y)).toAdd))
    (coords : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (pp : ι → PeriodPair)
    (sec : ∀ i, ∀ u ∉ (pp i).lattice, ∀ w ∉ (pp i).lattice, ℘[pp i] u ≠ ℘[pp i] w →
      ℘[pp i] (u+w) = ((℘'[pp i] u-℘'[pp i] w)/(2*(℘[pp i] u-℘[pp i] w)))^2 - ℘[pp i] u - ℘[pp i] w)
    (model : ∀ (φ : F →+* ℂ) (γ : F ≃ₐ[K] F),
      (∀ c, algebraMap Ext ℂ (algebraMap F Ext (γ c)) = φ c) →
      ∀ y, good y → ∀ i,
      let W := ((E i).baseChange Ext).baseChange ℂ
      ∃ (g : Ext ≃ₐ[K] Ext) (z : Point ((E i).baseChange Ext) → ℂ)
        (η : (pp i).lattice.toAddSubgroup →+ ℂ) (v : (pp i).lattice.toAddSubgroup),
      (∀ c, algebraMap Ext ℂ (g (algebraMap F Ext c)) = φ c) ∧
      (∀ u ∉ (pp i).lattice, ∀ v : (pp i).lattice.toAddSubgroup,
        tracePeriodZeta (pp i) (u+v.val) = tracePeriodZeta (pp i) u + η v) ∧
      (∀ P Q, z P + z Q - z (P+Q) ∈ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → z P ∉ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → ℘[pp i] (z P) = affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.b₂/12 ∧
        ℘'[pp i] (z P) = 2*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) true +
          W.a₁*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.a₃) ∧
      v.val = N • z (T y i) ∧
      ∀ j, coords (residuePoint ((e.trans s).symm (threeGridAction (e.trans s) (U γ) y)).toAdd) (i,j) = ![η v / N - tracePeriodZeta (pp i) (z (T y i)),
        ℘[pp i] (z (T y i)), ℘'[pp i] (z (T y i))] j)
    (σ : F →ₐ[K] ℂ) (hσ : ∀ a, σ a = algebraMap Ext ℂ (algebraMap F Ext a)) :
    ∃ values : A → ι × Fin 3 → F, ∃ coords' : (Fin d → Fin N) → ι × Fin 3 → ℂ,
    (∀ x, regular x → coords' x = coords x) ∧ ∀ φ : F →ₐ[K] ℂ,
    ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ, ∃ γ : F ≃ₐ[K] F,
    (∀ z, σ (γ z) = φ z) ∧ g = U γ ∧
    let flat := fun y : A => residuePoint ((e.trans s).symm y).toAdd
    let perm := threeGridAction (e.trans s) g
    ∀ (tangent : Matrix (Fin d) (Fin d) ℂ) (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars K)) (x : Vars → ℤ),
    let M := (tangent * matrix.map (eval₂Hom (algebraMap K ℂ) (fun a => (x a : ℂ))))ᵀ
    ∀ (V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (P : A → (Fin d → ℕ) → MvPolynomial Vars (MvPolynomial (ι × Fin 3) K))
    (chart cut : Finset A) {keep : A → Prop}
    (hc : chart.card * R^40 ≤ Fintype.card A) (ht : cut.card * R^40 ≤ Fintype.card A)
    {Ω : Set (Fin d → ℝ)} {η scale E₀ accuracy C₁ a₀ a₁ : ℝ}
    {α : Type} (p : MvPolynomial α F) (gen : (Fin d → ℂ) → α → ℂ)
    {D B : ℕ} {ρ δ radius C₀ : ℝ}
    (hD : p.totalDegree ≤ D) (hW : 1 ≤ radius) (hz : generatorBalls gen Ω η ρ radius)
    (hm : (∑ j ∈ p.support, ‖φ (p.coeff j)‖) * radius ^ D ≤ (2 : ℝ) ^ H)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (ha : 1 ≤ C₀) (hcut : 8 * ((bits : ℝ) / ρ + 2 * bits / η) ≤ L)
    (cost : (2 : ℝ) ^ H * (C₀ * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hB : B ≤ bits) (hd : J + d < bits)
    (hK : 2 * Real.pi ≤ C₀)
    (hdir : ∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ C₀)
    (hcard : (Fintype.card X : ℝ) ≤ (2:ℝ)^a₀)
    (hbits : a₀ + scale*(Q484.Scales.smoothR m)^(max (E₀+3) accuracy + 4) ≤ bits)
    (hcount : (2*(m:ℝ)^2+1)^d ≤ (2:ℝ)^a₁)
    (hmain : a₁ + H ≤ scale*(Q484.Scales.smoothR m)^C₁)
    (hk : ∀ x ∉ chart, keep x)
    (htube : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (flat x)) Ωᶜ)
    (hg : ∀ y, keep y → 3 * η ≤ Metric.infDist (gridPoint (flat (perm y))) Ωᶜ →
      let c := fun j => (gridPoint (flat (perm y)) j : ℂ)
      AnalyticAt ℂ (conjugatePolynomial φ.toRingHom p gen) c ∧ ∀ᶠ z in 𝓝 (0 : Fin d → ℂ),
        HasSum (fun k => eval₂Hom (eval₂Hom (algebraMap K ℂ) (coords' (flat (perm y))))
          (fun a => (x a : ℂ)) (P y k) * ∏ i, z i ^ k i) (conjugatePolynomial φ.toRingHom p gen (c + ∑ i, z i • symbolDirections M i))),
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
    let raw := productJet J (fun y k => MvPolynomial.map (eval₂Hom (algebraMap K F) (values y)) (P y k))
    let left := (waveShear ((p.trans (productPerm d J s)).trans p.symm) (raw.submatrix p p)).map (eval (fun a => (x a : F)))
    let basis := signedColumns J (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧ inv * (left.map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(scale*(Q484.Scales.smoothR m)^(max (E₀+3) accuracy + 4))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ (2:ℝ)^(scale*(Q484.Scales.smoothR m)^C₁) := by

  obtain ⟨values,c,hc,read⟩ := threeGridBetaBoxN6 (Vars := Vars) (J := J) (L := L) (m := m) (R := R)
    (H := H) (bits := bits) E card a ha good T ht nt e s U regular preserve coords pp sec model σ hσ
  refine ⟨values,c,hc,fun φ => ?_⟩
  obtain ⟨g,γ,hγ,hu,box⟩ := read φ
  refine ⟨g,γ,hγ,hu,?_⟩
  intro flat perm tangent matrix x M V hVM hl hr hn hm P chart cut keep hc ht Ω η scale E₀ accuracy C₁ a₀ a₁ α poly gen D B ρ δ radius C₀ hD hw hz hmass hη hρ hδ hregion ha hcut cost hB hd hC hdir hcard hbits hcount hmain hk htube hg
  have hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ (2:ℝ)^(scale*(Q484.Scales.smoothR m)^C₁) := by
    refine (mul_le_mul_of_nonneg_right hcount (by positivity : (0:ℝ) ≤ 2^H)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hmain
  exact box tangent matrix x V hVM hl hr hn hm P chart cut (keep := keep) hc ht
    poly gen hD hw hz hmass hη hρ hδ hregion ha hcut cost hB hd hC hdir
    (closePowN6 (by positivity) hcard hbits) hW hk htube hg
#print axioms threeGridCloseN6
end Q484.ChartPhysical

