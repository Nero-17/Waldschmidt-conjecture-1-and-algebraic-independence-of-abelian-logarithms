import Q484.JointCrystal.ManyPairAxisGeometry
namespace Q484.JointCrystal
open Q484.Scales Q484.SingleCrystal Filter
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.Crystal MvPolynomial Matrix
noncomputable section
set_option maxHeartbeats 4300000
variable {S L K : Type} [Fintype S] [DecidableEq S] [Field L] [CharZero L]
  [NormedField K] [CharZero K] {d : ℕ}
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
local notation "Axis" => ((Option S × Fin 2) × Fin 3)

variable (h : Fin d ≃ Letter S)

open Q484.HeightFull Q484.Smooth
local notation "Vars" => (Unit × P Lab)
variable [NumberField L] [IsUltrametricDist K] [CompleteSpace K] {R : Type} [CommRing R]
set_option backward.isDefEq.respectTransparency true
theorem manyPairAxisMask (φ : L →+* K) (A D : Option S → Polynomial L)
    (hn : ∀ s, (A s^3-27*D s^2).eval 0 ≠ 0) (i : R →+* K) (ρ p : ℝ)
    (ξi ξ₀ : Option S × Fin 2 → Fin d → Fin 2 → K)
    (T : Option S → L → (PowerSeries R →+* K) → Q484.CrystalFull.Frame K)
    (window : JetModelFortyWindow φ Prod.fst A D hn i ρ p ξi ξ₀ (manyPairUnitAxis h) T)
    {prime : ℕ} (hp : prime.Prime) (hnorm : ‖(prime:K)‖ = (prime:ℝ)⁻¹)
    {seq deg : ℕ → ℕ} (paper : PaperScale seq deg) {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c) :
    ∀ t : L, ‖φ t‖ < ρ →
    ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ t ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ t)^n) (e s)) ∧
    ∀ W L₀ : ℝ, 0 ≤ W → p ≤ (2:ℝ)^W → 0 < L₀ → ‖φ t‖ / ρ ≤ (2:ℝ)^(-L₀) →
    ∀ᶠ n in atTop,
    let P₀ := precision α (seq n) (deg n)
    let R₀ := smoothR (seq n)
    let H := ⌈P₀ * R₀^(c+2)⌉₊
    ∀ {F V U : Type} [Field F] [Algebra L F] (σ : F →+* K),
    σ.comp (algebraMap L F) = φ →
    ∀ (lift : S × Fin 5 → V) (B : S → Q484.CrystalFull.Frame K) (z : V → K)
    (_hz : ∀ j, fiveShears (fun l => z (lift (j,l))) = B j)
    (_ht : ∀ j : Option S, T j t e = j.elim (1 : Q484.CrystalFull.Frame K) B)

    {N : ℕ} (shift : Equiv.Perm (Multiplicative (Fin d → ZMod N)))
    (valid valid₁ : (Fin d → ZMod N) → Prop)
    (a₀ a₁ : (Fin d → ZMod N) → Values (F:=F) Lab)
    (pair : ∀ x, (valid₁ (shift.symm x).toAdd ↔ valid x.toAdd) ∧
      (valid x.toAdd → manyPairAxisGeometry h φ A D hn i σ e (a₀ x.toAdd) (a₁ (shift.symm x).toAdd)))
    (y : Multiplicative (Fin d → ZMod N))
    (J : ℕ) (q : U → MvPolynomial Vars L) (u : U) (k : Fin d → ℕ)
    (_hj : (Finsupp.equivFunOnFinite.symm k).degree < J),
    let f := fun v => manyPairJetSource (q v)
    ∀ D₀ b₀ : ℕ, (f u).totalDegree ≤ D₀ → 0 < b₀ →
    MvPolynomial.C (b₀ : L) * f u ∈ jetIntegral _ (integralClosure ℤ L).toSubring →
    (D₀:ℝ) ≤ P₀*R₀^c → (J:ℝ) ≤ P₀*R₀^c → Real.log b₀ ≤ P₀*R₀^c →
    let Q := fun v => jetManyTransport Prod.fst A D (f v) t H
    let raw := σ (Q484.HeightFull.jetAtPoint (denom Lab)
      (fun l => frameManyW (fun j => (A j.1).eval t) (fun _ j => Empty.elim j) (manyPairUnit h L l))
      q (point (valid₁ y.toAdd) (a₁ y.toAdd)) u k)
    let poly := eval z (MvPolynomial.map σ (manyPairSymbolicJet (denom Lab)
      (manyPairSymbolicW h lift F (fun j => (A j.1).eval 0))
      (fun v => rename (manyPairJetRename S) (Q v)) (point (valid (shift y).toAdd) (a₀ (shift y).toAdd)) u k))
    ∀ m : ℝ, 0 ≤ m → ‖raw‖ ≤ (2:ℝ)^m →
    Q484.Tensor.localPair ((2:ℝ)^m) ((2:ℝ)^(-40*P₀)) raw poly := by

  intro t ht
  obtain ⟨e,ex,es,bound⟩ := manyPairScaledMask h φ A D hn i ρ p ξi ξ₀ T window hp hnorm paper hα hc t ht
  refine ⟨e,ex,es,?_⟩
  intro W L₀ hW hw hL hl
  filter_upwards [bound W L₀ hW hw hL hl] with n step
  intro P₀ R₀ H F V U _ _ σ hφ lift B z hz hT N shift valid valid₁ a₀ a₁ pair y J q u k hj
  have hpair := pair (shift y)
  rw [Equiv.symm_apply_apply] at hpair
  exact step σ hφ lift B z hz hT (a₀ (shift y).toAdd) (a₁ y.toAdd) hpair.1 J q u k hj
    (fun hy => hpair.2 (hpair.1.mp hy))
#print axioms manyPairAxisMask
end
end Q484.JointCrystal
