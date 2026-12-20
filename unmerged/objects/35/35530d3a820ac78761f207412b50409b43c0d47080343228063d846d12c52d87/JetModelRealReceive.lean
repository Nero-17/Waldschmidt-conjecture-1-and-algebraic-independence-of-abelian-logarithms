import Q484.CrystalFull.JetModelRealWindow
namespace Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix Q484.Smooth
variable {σ ι τ : Type*} {K F : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [Fintype σ] [Fintype ι] [Fintype τ] [Nonempty τ] [IsUltrametricDist K] [CompleteSpace K]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4500000 in
open scoped Classical in
theorem jetModelRealWindow [IsAlgClosed K] (φ : F →+* K) (R : Subring K) [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] (ℓ : ℕ) [CharP (ResidueField (PowerSeries R)) ℓ]
    (mem : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1) (hp : ℓ.Prime)
    (slot : ι → τ) (c : Fin 5 → R) (dir : τ → Fin 5 → R) (C : Fin 5 → F) (D : τ → Fin 5 → F)
    (eqC : φ ∘ C = R.subtype ∘ c) (eqD : ∀ t, φ ∘ D t = R.subtype ∘ dir t)
    (ell : ∀ t, ((jetModelFive c (dir t)).map (Polynomial.evalRingHom 0)).IsElliptic)
    (count : ∀ t, ∀ d : ℕ, ¬ ℓ ∣ d → Nat.card {T :
      ((jetModelFive C (D t)).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))).toAffine.Point //
        d • T = 0} = d^2)
    (ρ : ℝ) (hr : ρ < 1) (ξi ξ₀ ξstar : ι → σ → Fin 2 → K)
    (U : τ → F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K) :
    let A := fun t => (jetModelFive C (D t)).c₄ * Polynomial.C (12:F)⁻¹
    let B := fun t => (jetModelFive C (D t)).c₆ * Polynomial.C (216:F)⁻¹
    ∀ h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0,
    JetModelFortyWindow φ slot A B h R.subtype ρ (ℓ:ℝ) ξi ξ₀ ξstar U →
    JetModelRealWindow φ R ℓ slot c dir C D ρ ξi ξ₀ ξstar U := by
  intro A B h win
  unfold JetModelRealWindow
  intro i _ _ J₀ a₁ a₃ b₂ W E₀
  obtain ⟨E,all⟩ := win
  refine ⟨E,?_⟩
  intro u hu
  obtain ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,last⟩ := all u hu
  refine ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,?_⟩
  intro E₁ n hn prime
  letI := jetModelFrac_charZero K
  letI := ell
  choose m v₀ v₁ B₀ B₁ data using fun t => jetModelRealMark (σ:=σ)
    φ R ℓ mem hp c (dir t) C (D t) eqC (eqD t) (count t) u (hu.trans hr)
    e ex es (n t) (hn t) (prime t) (h t)
  refine ⟨v₀,v₁,B₀,B₁,fun t => ⟨(data t).1,(data t).2.1⟩,?_⟩
  intro T ht nt
  choose x y b mark using fun j => (data (slot j)).2.2 (T j) (ht j) (nt j)
  refine ⟨x,y,b,fun j => (mark j).2,?_⟩
  intro marked n₀ l J d hj f
  exact last marked n₀ l (fun _ => FractionRing (PowerSeries K))
    (fun j => killedBy (n (slot j)*m (slot j)) (W (slot j)).toAffine.Point)
    a₁ a₃ b₂ x y b J d hj f (fun j => (mark j).1)
end Q484.CrystalFull
