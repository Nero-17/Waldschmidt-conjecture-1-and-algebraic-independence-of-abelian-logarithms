import Q484.JointCrystal.ManyPairSharedLocal
import Q484.JointCrystal.ManyPairTaylorGauss
import Q484.SingleCrystal.StreamSharedCut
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
theorem manyPairSharedLocalScale (φ : L →+* K) (A D : Option S → Polynomial L)
    (hn : ∀ s, (A s^3-27*D s^2).eval 0 ≠ 0) (i : R →+* K) (ρ p : ℝ)
    (ξi ξ₀ : Option S × Fin 2 → Fin d → Fin 2 → K)
    (T : Option S → L → (PowerSeries R →+* K) → Q484.CrystalFull.Frame K)
    (window : JetModelFortyWindow φ Prod.fst A D hn i ρ p ξi ξ₀ (manyPairUnitAxis h) T)
    {prime : ℕ} (hp : prime.Prime) (hnorm : ‖(prime:K)‖ = (prime:ℝ)⁻¹)
    {seq deg : ℕ → ℕ} (paper : PaperScale seq deg) {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c) :
    let r := fun s => jetStandardBase (σ := Fin d) φ (A s) (D s) (hn s)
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
    (Ω G : Option S × Fin 2 → Type) [∀ j, Field (Ω j)] [∀ j, CharZero (Ω j)] [∀ j, Algebra K (Ω j)] [∀ j, AddCommGroup (G j)]
    (a₁ a₃ b₂ : Option S → PowerSeries R) (x y b : Option S × Fin 2 → PowerSeries R) (J : ℕ)
    {ok : Prop} (a : Values (F:=F) Lab) (ho : ok) (ha : a.X = 0)
    (hx : ∀ j, σ (a.W j) = i (PowerSeries.constantCoeff (x j)) +
      i (PowerSeries.constantCoeff (b₂ j.1))/12)
    (hy : ∀ j, σ (a.W' j) = 2*i (PowerSeries.constantCoeff (y j)) +
      i (PowerSeries.constantCoeff (a₁ j.1))*i (PowerSeries.constantCoeff (x j)) +
      i (PowerSeries.constantCoeff (a₃ j.1)))
    (hb : ∀ j, σ (a.B j) = i (PowerSeries.constantCoeff (b j)) +
      i (PowerSeries.constantCoeff (a₁ j.1))/2)
    {ok₁ : Prop} (a₁v : Values (F:=F) Lab) (ho₁ : ok₁) (ha₁ : a₁v.X = 0)
    (hx₁ : ∀ j, σ (a₁v.W j) = e (x j) + e (b₂ j.1)/12)
    (hy₁ : ∀ j, σ (a₁v.W' j) = 2*e (y j) + e (a₁ j.1)*e (x j) + e (a₃ j.1))
    (hb₁ : ∀ j, σ (a₁v.B j) = e (b j) + e (a₁ j.1)/2)
    (q : U → MvPolynomial Vars L) (u : U) (k : Fin d → ℕ) (_hj : (Finsupp.equivFunOnFinite.symm k).degree < J)
    (mark : ∀ j : Option S × Fin 2, let z := jetLongNumerator (a₁ j.1) (a₃ j.1) (b₂ j.1) (x j) (y j) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r j.1).c (r j.1).B (r j.1).α (r j.1).β)),

    let f := fun v => manyPairJetSource (q v)
    ∀ D₀ b₀ : ℕ, (f u).totalDegree ≤ D₀ → 0 < b₀ →
    MvPolynomial.C (b₀ : L) * f u ∈ jetIntegral _ (integralClosure ℤ L).toSubring →
    (D₀:ℝ) ≤ P₀*R₀^c → (J:ℝ) ≤ P₀*R₀^c → Real.log b₀ ≤ P₀*R₀^c →
    let Q := fun v => jetManyTransport Prod.fst A D (f v) t H
    let raw := σ (Q484.HeightFull.jetAtPoint (denom Lab)
      (fun l => frameManyW (fun j => (A j.1).eval t) (fun _ j => Empty.elim j) (manyPairUnit h L l))
      q (point ok₁ a₁v) u k)
    let poly := eval z (MvPolynomial.map σ (manyPairSymbolicJet (denom Lab)
      (manyPairSymbolicW h lift F (fun j => (A j.1).eval 0))
      (fun v => rename (manyPairJetRename S) (Q v)) (point ok a) u k))
    ∀ m : ℝ, 0 ≤ m → ‖raw‖ ≤ (2:ℝ)^m →
    Q484.Tensor.localPair ((2:ℝ)^m) ((2:ℝ)^(-40*P₀)) raw poly := by
  intro r
  obtain ⟨E,hE⟩ := jetModelSharedPair φ Prod.fst A D hn i ρ p ξi ξ₀ (manyPairUnitAxis h) T window
  intro t ht
  obtain ⟨e,ex,es,bound⟩ := hE t ht
  refine ⟨e,ex,es,?_⟩
  intro W L₀ hW hw hL hl
  filter_upwards [streamSharedCut paper hα (show 0 ≤ c+1 by linarith) E hW hL,
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop 4)] with n cut hr
  intro P₀ R₀ H F V U _ _ σ hφ
  subst φ
  intro lift B z hz hT Ω G _ _ _ _ a₁ a₃ b₂ x y b J ok a ho ha hx hy hb ok₁ a₁v ho₁ ha₁ hx₁ hy₁ hb₁ q u k hj mark f D₀ b₀ hf hb₀ hint hd₀ hj₀ hlog Q raw poly m hmp hraw
  have hP : 0 ≤ P₀ := by unfold P₀ precision; positivity
  change 4 ≤ R₀ at hr
  have hR : 1 ≤ R₀ := by linarith
  have hR₀ : 0 < R₀ := by linarith
  have hstep : P₀*R₀^c ≤ P₀*R₀^(c+1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) hP
  obtain ⟨hM,hb',hm⟩ := manyPairTaylorGaussScale (F:=L) (s:=c) hp hnorm hb₀ hr hP
    (hlog.trans (by linarith [show 0 ≤ P₀*R₀^c by positivity]))
  have hH := cut D₀ J b₀ (hd₀.trans hstep) (hj₀.trans hstep) hb'
  rw [show c+1+1 = c+2 by ring] at hH
  refine bound Ω G a₁ a₃ b₂ x y b J _ hj (f u) mark D₀ b₀ hf hb₀ hint W L₀ P₀ b₀ hW hw hL hl hM (hm _ _ hint) H hH raw poly m hP hmp hraw ?_ ?_
  · exact manyPairMovingLong h σ A t q e a₁ a₃ b₂ x y b a₁v ho₁ ha₁ hx₁ hy₁ hb₁ u k
  · simp only [hT]
    exact manyPairReceiveLong h lift σ B z hz A D f t H i a₁ a₃ b₂ x y b a ho ha hx hy hb u k

#print axioms manyPairSharedLocalScale
end
end Q484.JointCrystal


