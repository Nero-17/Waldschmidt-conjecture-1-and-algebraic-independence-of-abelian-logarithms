import Q484.CrystalFull.JetStandardBase
namespace Q484.CrystalFull
open MvPowerSeries
variable {σ F K Ω : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Field Ω] [CharZero Ω] [Algebra K Ω]

theorem jetStandard_rates (φ : F →+* K) (A B : Polynomial F)
    (h : (A^3-27*B^2).eval 0 ≠ 0)
    (D : Derivation K Ω Ω) (ι : PowerSeries K →ₐ[K] Ω)
    (diff : ∀ f, D (ι f) = ι (PowerSeries.derivative f)) :
    let r := jetStandardBase (σ := σ) φ A B h
    (2*ι r.c)^3-27*(ι r.B)^2 ≠ 0 ∧
    D (2*ι r.c) = -4*ι r.α*(2*ι r.c)-6*ι r.β*ι r.B ∧
    D (ι r.B) = -6*ι r.α*ι r.B-ι r.β*(2*ι r.c)^2/3 := by
  let Δ := A^3-27*B^2
  have hd : (Δ.map φ).eval 0 ≠ 0 := by
    have e : (Δ.map φ).eval 0 = φ (Δ.eval 0) := by
      simpa using (Polynomial.eval_map_apply φ Δ (0:F))
    rw [e]
    exact (map_ne_zero φ).mpr h
  let w := jetDiscSeries (Δ.map φ)
  let g : Bool → Ω := ι ∘ w
  have hu : D (g false) = 1 := by
    change D (ι PowerSeries.X) = 1
    rw [diff,PowerSeries.derivative_X,map_one]
  have hw : Polynomial.aeval (g false) ((A.map φ)^3-27*(B.map φ)^2) * g true = 1 := by
    have eq := congrArg ι (jetDisc_product _ hd)
    rw [map_mul,map_one,← Polynomial.aeval_algHom_apply] at eq
    have e : Δ.map φ = (A.map φ)^3-27*(B.map φ)^2 := by
      simp [Δ,Polynomial.map_ofNat]
    rw [← e]
    exact eq
  have rates := jetConnection_rates D g (A.map φ) (B.map φ) hu hw
  intro r
  have a : 2*ι r.c = Polynomial.aeval (g false) (A.map φ) := by
    change 2*ι (Polynomial.aeval (PowerSeries.X : PowerSeries K) (A.map φ) *
      PowerSeries.C (2:K)⁻¹) = _
    have e : 2 * PowerSeries.C (2:K)⁻¹ = 1 := by
      rw [← map_ofNat PowerSeries.C 2,← map_mul,mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0),map_one]
    rw [← map_ofNat ι 2,← map_mul,mul_left_comm,e,mul_one,← Polynomial.aeval_algHom_apply]
    rfl
  have b : ι r.B = Polynomial.aeval (g false) (B.map φ) := by
    change ι (Polynomial.aeval (PowerSeries.X : PowerSeries K) (B.map φ)) = _
    rw [← Polynomial.aeval_algHom_apply]
    rfl
  have hom (P : MvPolynomial Bool K) :
      ι (MvPolynomial.aeval w P) = MvPolynomial.aeval g P := by
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C,MvPolynomial.aeval_C,AlgHom.commutes]
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,MvPolynomial.aeval_X,MvPolynomial.aeval_X]; rfl
  have ha : ι r.α = MvPolynomial.aeval g (baseAlpha (A.map φ) (B.map φ)) := hom _
  have hb : ι r.β = MvPolynomial.aeval g (baseBeta (A.map φ) (B.map φ)) := hom _
  rw [a,b,ha,hb]
  exact rates

end Q484.CrystalFull

