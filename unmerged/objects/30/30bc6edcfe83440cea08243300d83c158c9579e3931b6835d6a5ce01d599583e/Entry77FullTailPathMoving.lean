import Q484.Katz.Entry77FullTailPath
import Q484.Katz.Entry77SplitDegree
namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull Q484.Smooth MvPowerSeries Matrix
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

def Entry77FullTailPathMoving {σ F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K] [Fintype σ]
    (E₀ E₁ : WeierstrassCurve F) (Bp : Matrix (Fin 2) (Fin 2) K)
    (ξ₀ : Fin 2 → σ → Fin 2 → K) (p : ℝ) : Prop :=
    let φ := algebraMap F K
    let i := (traceTransportBall K).subtype
    let c := fun _ : Fin 2 => ()
    ∃ u : F, u ≠ 0 ∧ ∃ ρ : ℝ, ‖φ u‖ < ρ ∧ ρ < 1 ∧ Entry77IntegralPath (K:=K) E₀ E₁ u ∧
    let W₀ := jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E₁ u)
    let A := fun _ : Unit => W₀.c₄ * Polynomial.C (12:F)⁻¹
    let B := fun _ : Unit => W₀.c₆ * Polynomial.C (216:F)⁻¹
    ∃ h : (A ()^3-27*B ()^2).eval 0 ≠ 0,
    let r := fun s => jetStandardBase (σ := σ) φ (A s) (B s) h
    ∃ E d₀ r₀ k : ℕ, ∃ C₀ : ℝ, 0 < d₀ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧
    ∃ e : PowerSeries (traceTransportBall K) →+* K, e PowerSeries.X = φ u ∧
    (∀ s, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (Ω G : (Fin 2) → Type) [∀ j, Field (Ω j)] [∀ j, CharZero (Ω j)] [∀ j, Algebra K (Ω j)] [∀ j, AddCommGroup (G j)]
    (a₁ a₃ b₂ : Unit → PowerSeries (traceTransportBall K)) (x y b : (Fin 2) → PowerSeries (traceTransportBall K))

    (mark : ∀ j, let z := jetLongNumerator (a₁ (c j)) (a₃ (c j)) (b₂ (c j)) (x j) (y j) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (c j)).c (r (c j)).B (r (c j)).α (r (c j)).β)),
    let ξ := ξ₀
    let T := jetPointFamily (jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval 0)/2) (fun j k => Bp *ᵥ ξ j k)
    let S := jetPointFamily (jetManyLongAt c e a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval u)/2) ξ
    ∀ (q : MvPolynomial Entry77Vars F) (J₀ : ℕ) (W L P R : ℝ),
    0 ≤ W → p ≤ (2:ℝ)^W → 0 < L → ‖φ u‖ / ρ ≤ (2:ℝ)^(-L) →
    let D := q.totalDegree
    let H := ⌈(W*(E*(D+(J₀+1)+1) : ℕ) + 40*(P+R/40))/L⌉₊
    let den := r₀^(D+H*k)*(H.factorial*d₀^H)
    let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+C₀*((D:ℝ)+H)
    ∀ m ∈ q.support,
    let f := entry77Moving (F:=F) m
    let Q := jetManyTransport c A B f u H
    0 < den ∧ Real.log den ≤ cost ∧
    Q.totalDegree ≤ D+H*k ∧
    MvPolynomial.C (den : F) * Q ∈ jetIntegral _ (integralClosure ℤ F).toSubring ∧
    (∀ ψ : F →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map ψ (MvPolynomial.C (den : F) * Q)))) ≤
      2*cost) ∧
    ∀ d : σ →₀ ℕ, d.degree ≤ J₀ →
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ Q))‖ ≤ (2:ℝ)^(-40*(P+R/40))

theorem Entry77FullTailPath.moving {σ F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K] [Fintype σ]
    {E₀ E₁ : WeierstrassCurve F} {Bp : Matrix (Fin 2) (Fin 2) K}
    {ξ₀ : Fin 2 → σ → Fin 2 → K} {p : ℝ}
    (tail : Entry77FullTailPath E₀ E₁ Bp ξ₀ p) :
    Entry77FullTailPathMoving E₀ E₁ Bp ξ₀ p := by
  classical
  unfold Entry77FullTailPath at tail
  unfold Entry77FullTailPathMoving
  intro φ i c
  obtain ⟨u,hu,ρ,hr,hr',path,h,E,d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,run⟩ := tail
  refine ⟨u,hu,ρ,hr,hr',path,?_⟩
  intro W₀ A B
  refine ⟨h,?_⟩
  intro r
  refine ⟨E,d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,?_⟩
  intro Ω G ff cc aa gg a₁ a₃ b₂ x y b mark ξ T S q J₀ W L P R hW hw hL hl D H den cost m hm f Q
  have hf : f.totalDegree ≤ D := (Nat.le_add_left _ _).trans (entry77SplitDegree q hm)
  have hi : MvPolynomial.C ((1:ℕ):F) * f ∈ jetIntegral _ (integralClosure ℤ F).toSubring := by
    rw [Nat.cast_one,map_one,one_mul]
    intro z
    unfold f entry77Moving
    rw [MvPolynomial.coeff_monomial]
    split <;> simp
  have hg : jetGaussNorm φ f ≤ 1 := by
    apply Finset.sup'_le
    intro z _
    simp only [f,entry77Moving,MvPolynomial.coeff_monomial]
    split <;> simp
  have get (d : σ →₀ ℕ) (hd' : d.degree ≤ J₀) :=
    run Ω G a₁ a₃ b₂ x y b (J₀+1) d (Nat.lt_succ_of_le hd') f mark D 1 hf
      Nat.one_pos hi W L (P+R/40) 1 hW hw hL hl zero_le_one hg
  simp only [max_self, Real.logb_one, add_zero, mul_one, Nat.cast_one, Real.log_one, zero_add] at get
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := get 0 (by simp)
  refine ⟨h₁,h₂,h₃,h₄,?_,fun d hd' => (get d hd').2.2.2.2.2⟩
  intro ψ
  have hm₁ : simplexMass (MvPolynomial.map ψ f) ≤ 1 := by
    unfold f entry77Moving
    rw [MvPolynomial.map_monomial,map_one]
    exact (simplexMass_monomial _ _).trans norm_one.le
  have hv := h₅ ψ
  rw [max_eq_left hm₁,Real.log_one,zero_add] at hv
  exact hv
#print axioms Entry77FullTailPath.moving
end Q484.Katz
