import Q484.Readout.SectionEval
import Q484.Readout.GridJetValues

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase MvPolynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {I F : Type} [Field F] {n : ℕ}

def nodeDerivativePolynomial (D : Fin n → Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (q : MvPolynomial I F) (k : Fin n → ℕ) : MvPolynomial I F :=
  wordCoefficient (fun a : Fin (∑ i, k i) → Fin n =>
    C (((∑ i, k i).factorial : F)⁻¹) * wordDeriv (fun i => D i) a q) k

set_option maxHeartbeats 1800000 in
theorem nodeDerivativeFamily (σ : F →+* ℂ)
    (D : Fin n → Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (z : (Fin n → ℂ) → I → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (fun w => z w j) 0)
    (hd : ∀ (v : Fin n → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun u : ℂ => z (u • v) j)
        (∑ i, v i * eval (z (t • v)) (MvPolynomial.map σ (D i (X j)))) t)
    (q : MvPolynomial I F) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      HasSum (fun k => eval (z 0) (MvPolynomial.map σ (nodeDerivativePolynomial D q k)) *
        ∏ i, w i ^ k i) (eval (z w) (MvPolynomial.map σ q)) := by
  let f := fun p : MvPolynomial I F => fun w => eval (z w) (MvPolynomial.map σ p)
  have han (p : MvPolynomial I F) : AnalyticAt ℂ (f p) 0 := by
    induction p using MvPolynomial.induction_on with
    | C a => simp only [f, map_C, eval_C]; exact analyticAt_const
    | add p r hp hr => simpa only [f, map_add] using! hp.add hr
    | mul_X p j hp => simpa only [f, map_mul, map_X, eval_X] using! hp.mul (ha j)
  have hdir (v : Fin n → ℂ) (p : MvPolynomial I F) :
      ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt (fun u : ℂ => f p (u • v))
        (∑ i, v i * f (D i p) (t • v)) t := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hc (i : Fin n) : D i (C a) = 0 := (D i).map_algebraMap a
      filter_upwards with t
      simp only [f, hc, map_zero, mul_zero, Finset.sum_const_zero, map_C, eval_C]
      exact hasDerivAt_const _ _
    | add p r hp hr =>
      filter_upwards [hp, hr] with t h₁ h₂
      simpa only [f, map_add, mul_add, Finset.sum_add_distrib] using! h₁.add h₂
    | mul_X p j hp =>
      filter_upwards [hp, hd v j] with t h₁ h₂
      have h := h₁.mul h₂
      simp only [f, map_mul, map_X, eval_X, Derivation.leibniz, smul_eq_mul,
        map_add, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum] at h ⊢
      convert h using 1
      rw [add_comm]
      congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  obtain ⟨r,hr,hs⟩ := algebraicJet_series (RingHom.id ℂ) (fun i => D i)
    (fun p => f p 0) f (fun _ => rfl) hdir q (han q)
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℂ) hr] with w hw
  refine (hs w (by simpa [Metric.mem_ball] using hw)).congr_fun ?_
  intro k
  apply congrArg (fun c => c * ∏ i, w i ^ k i)
  simp only [RingHom.id_apply, algebraicJet, nodeDerivativePolynomial, wordCoefficient,
    f, map_sum, apply_ite (MvPolynomial.map σ), apply_ite (eval (z 0)), map_zero,
    map_mul, map_C, eval_C, map_inv₀, map_natCast, div_eq_mul_inv, mul_comm]

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}

def nodeTranslate (B : RegularChart E.total base ρ)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (x : fieldRows E.total ℂ) (b : ℂ) (y : Fin n → ρ → ℂ) (w : Fin n → ℂ) :
    Unit ⊕ (Option (Fin n) × ρ) → ℂ
  | .inl _ => b
  | .inr (none,j) => sectionAt B (B.coord j) (x + exp (t.symm w))
  | .inr (some i,j) => y i j

set_option maxHeartbeats 2400000 in
theorem nodeTranslate_hasSum (B : RegularChart E.total base ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (h : complexExponential E exp)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (x : fieldRows E.total ℂ) (hx : x.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ B.U)
    (b : ℂ) (y : Fin n → ρ → ℂ)
    (Δ : Fin n → Γ(E.total.left, B.U) → Γ(E.total.left, B.U))
    (hΔ : ∀ u : fieldRows E.total ℂ, ∀ hu : u.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ B.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart B u hu s).germ ()) =
        sectionValue B.U (Δ i s) u.toMul.left hu)
    (σ : F →+* ℂ)
    (D : Fin n → Derivation F (MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
      (MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F))
    (hc : ∀ i, D i (X (.inl ())) = 0)
    (hf : ∀ i l j, D i (X (.inr (some l,j))) = 0)
    (hm : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), ∀ i j,
      eval (nodeTranslate B exp t x b y w) (MvPolynomial.map σ (D i (X (.inr (none,j))))) =
        sectionAt B (Δ i (B.coord j)) (x + exp (t.symm w)))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      HasSum (fun k => eval (nodeTranslate B exp t x b y 0)
        (MvPolynomial.map σ (nodeDerivativePolynomial D q k)) * ∏ i, w i ^ k i)
        (eval (nodeTranslate B exp t x b y w) (MvPolynomial.map σ q)) := by
  apply nodeDerivativeFamily
  · rintro (⟨⟩ | ⟨(_ | l),j⟩)
    · exact analyticAt_const
    · exact sectionAt_analytic B h t x hx (B.coord j)
    · exact analyticAt_const
  · intro v
    rintro (⟨⟩ | ⟨(_ | l),j⟩)
    · filter_upwards with a
      simp only [hc, map_zero, mul_zero, Finset.sum_const_zero]
      exact hasDerivAt_const a b
    · have ht : Tendsto (fun a : ℂ => a • v) (𝓝 0) (𝓝 0) := by
        simpa using! (continuous_id.smul continuous_const :
          Continuous (fun a : ℂ => a • v)).continuousAt (x := 0) |>.tendsto
      filter_upwards [ht.eventually hm, sectionAt_directional B h t x hx Δ hΔ v (B.coord j)]
        with a ha hd
      simp only [ha]
      exact hd
    · filter_upwards with a
      simp only [hf, map_zero, mul_zero, Finset.sum_const_zero]
      exact hasDerivAt_const a (y l j)

set_option maxHeartbeats 3000000 in
theorem nodeDerivativeFamily_points [Algebra K F] (B : RegularChart E.total base ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (h : complexExponential E exp)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (s : ℂ) (points : Option (Fin n) → fieldRows E.total ℂ)
    (hx : ∀ j, (points j).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ B.U)
    (Δ : Fin n → Γ(E.total.left, B.U) → Γ(E.total.left, B.U))
    (hΔ : ∀ u : fieldRows E.total ℂ, ∀ hu : u.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ B.U,
      ∀ a i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart B u hu a).germ ()) =
        sectionValue B.U (Δ i a) u.toMul.left hu)
    (P : Fin n → ρ → MvPolynomial ρ K)
    (hP : letI := (sectionConstants B).toAlgebra
          ∀ i j, aeval B.coord (P i j) = Δ i (B.coord j))
    (σ : F →ₐ[K] ℂ)
    (D : Fin n → Derivation F (MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
      (MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F))
    (hc : ∀ i, D i (X (.inl ())) = 0)
    (hf : ∀ i l j, D i (X (.inr (some l,j))) = 0)
    (hm : ∀ i j, D i (X (.inr (none,j))) =
      rename (fun u => Sum.inr (none,u)) (MvPolynomial.map (algebraMap K F) (P i j)))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F) :
    let z := fun w : Fin n → ℂ => Sum.elim (fun _ : Unit => s)
      (fun ji : Option (Fin n) × ρ => sectionAt B (B.coord ji.2)
        (points ji.1 + exp (t.symm (if ji.1 = none then w else 0))))
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      HasSum (fun k => eval (z 0) (MvPolynomial.map σ.toRingHom (nodeDerivativePolynomial D q k)) *
        ∏ i, w i ^ k i) (eval (z w) (MvPolynomial.map σ.toRingHom q)) := by
  letI := (sectionConstants B).toAlgebra
  intro z
  let y := fun l j => sectionAt B (B.coord j) (points (some l))
  have hz : z = nodeTranslate B exp t (points none) s y := by
    funext w a
    rcases a with ⟨⟩ | ⟨(_ | l),j⟩ <;> simp [z, nodeTranslate, y]
  rw [hz]
  refine nodeTranslate_hasSum B h t _ (hx none) s y Δ hΔ σ.toRingHom D hc hf ?_ q
  obtain ⟨_,_,he,_⟩ := translatedSection B (points none) (hx none) 0 h t
  filter_upwards [he] with w hw
  obtain ⟨hu,_⟩ := hw
  let u := points none + exp (t.symm w)
  have hev (p : MvPolynomial ρ K) :
      eval (nodeTranslate B exp t (points none) s y w)
        (MvPolynomial.map σ.toRingHom
          (rename (fun j => Sum.inr (none,j)) (MvPolynomial.map (algebraMap K F) p))) =
        sectionRing B u.toMul hu (aeval B.coord p) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [map_C, rename_C, eval_C, aeval_C]
      exact (σ.commutes a).trans (sectionRing_constants B u.toMul hu a).symm
    | add p r hp hr => simp only [map_add, hp, hr]
    | mul_X p j hp =>
      simp only [map_mul, map_X, rename_X, eval_X, aeval_X, hp]
      congr 1
      change sectionAt B (B.coord j) u = _
      rw [sectionAt, dif_pos hu, sectionRing_apply]
  intro i j
  rw [hm, hev, hP, sectionRing_apply]
  change _ = sectionAt B _ u
  rw [sectionAt, dif_pos hu]

end
end Q484.Readout


