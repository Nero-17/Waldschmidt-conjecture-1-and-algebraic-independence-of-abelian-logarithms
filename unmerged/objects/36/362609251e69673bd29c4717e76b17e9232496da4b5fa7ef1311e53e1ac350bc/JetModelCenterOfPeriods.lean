import Q484.CrystalFull.JetModelJin
import Q484.CrystalFull.JetModelCenterPeriods
namespace Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix
variable {σ I : Type*} {K F : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Fintype σ] [Fintype I] [IsUltrametricDist K] [CompleteSpace K]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2500000 in
open scoped Classical in
theorem jetModelCenterOfPeriods [IsAlgClosed K] [Algebra K ℂ] (φ : F →+* K) (R : Subring K) [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] (ℓ : ℕ) [CharP (ResidueField (PowerSeries R)) ℓ]
    (mem : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    (hp : ℓ.Prime) (c d₀ : Fin 5 → R) (C D : Fin 5 → F)
    (eqC : φ ∘ C = R.subtype ∘ c) (eqD : φ ∘ D = R.subtype ∘ d₀)
    [((jetModelFive c d₀).map (Polynomial.evalRingHom 0)).IsElliptic]
    (ρ p N : ℝ) (a v : Fin 5 → K)
    (P Z : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    (radius : ρ < 1)
    (periods : let W := ((jetModelFive C D).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))).toAffine
      ∃ (exp : ℂ →+ ((W.baseChange K).baseChange ℂ).Point) (Λ : ℤ × ℤ →+ ℂ),
        Function.Surjective exp ∧ Function.Injective Λ ∧ ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (geo : JetModelGeometry (σ:=σ) (I:=I) φ R c d₀ C D ρ p N a v P Z) :
    JetModelAlgebraicLayer (σ:=σ) (I:=I) φ R ℓ c d₀ C D ρ p N a v P Z := by
  exact jetModelCenterPeriods φ R ℓ mem hp c d₀ C D eqC eqD ρ p N a v P Z radius periods
    (fun _ _ _ W _ n _ => jetModelJin W n) geo
end Q484.CrystalFull
