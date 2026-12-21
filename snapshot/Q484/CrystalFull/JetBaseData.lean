import Q484.CrystalFull.JetMarkedSection
import Q484.CrystalFull.JetTransportRadius

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ ι F K Ω G : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
  [IsUltrametricDist K] [Fintype σ] [Fintype ι] [Field Ω] [CharZero Ω]
  [Algebra K Ω] [AddCommGroup G]

structure JetBaseData (σ F K : Type*) [Field F] [CharZero F] [NormedField K] [CharZero K]
    (φ : F →+* K) (Δ : Polynomial F) where
  w : Bool → PowerSeries K
  x : w false = PowerSeries.X
  inv : jetULift (σ := σ) (w true) =
    (Polynomial.aeval (X none : MvPowerSeries (Option σ) K) (Δ.map φ))⁻¹
  α : PowerSeries K
  β : PowerSeries K
  c : PowerSeries K
  B : PowerSeries K
  k : PowerSeries K
  l : PowerSeries K
  hk : 6*k = c*β
  hl : 2*l = β
  polyα : MvPolynomial Bool F
  polyβ : MvPolynomial Bool F
  polyC : MvPolynomial Bool F
  polyK : MvPolynomial Bool F
  hα : jetEval φ (jetULift (σ := σ) ∘ w) polyα = jetULift α
  hβ : jetEval φ (jetULift (σ := σ) ∘ w) polyβ = jetULift β
  hC : jetEval φ (jetULift (σ := σ) ∘ w) polyC = jetULift c
  hK : jetEval φ (jetULift (σ := σ) ∘ w) polyK = 4*jetULift k
  dw : pderiv none (jetULift (σ := σ) (w true)) =
    jetEval φ (jetULift ∘ w) (baseReciprocal Δ)

variable {φ : F →+* K} {Δ : Polynomial F}

noncomputable def JetBaseData.field (r : JetBaseData σ F K φ Δ) :
    Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F) :=
  polynomialField (horizontalField r.polyα r.polyβ r.polyC r.polyK (baseReciprocal Δ))

theorem JetBaseData.jets (r : JetBaseData σ F K φ Δ) {u : K}
    (a : ι → JetFrameData σ K u) (z : ι × Fin 3 → PowerSeries K)
    (q : ∀ i, JetMarkedSection K Ω G (z (i,0)) (z (i,1)) (z (i,2))
      (a i).c.val r.B r.α r.β)
    (hc : ∀ i, (a i).c.val = r.c)
    (hl : ∀ i, (a i).L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * (a i).L) :
    ∃ g : HorizontalCoordinates ι → MvPowerSeries (Option σ) K,
      (∀ i, g (.inr i) = jetULift (r.w i)) ∧
      (∀ ij, jetZeroRestriction (g (.inl ij)) = z ij) ∧
      (∀ i, jetFrameAlong (a i) (fun j => g (.inl (i,j)))) ∧
      (∀ i, pderiv none (g i) = jetEval φ g (r.field (MvPolynomial.X i))) := by
  choose f hf along dx dy db using fun i => JetMarkedSection.jets (a i)
    (fun j => z (i,j)) r.B r.α r.β r.k r.l (q i) (by rw [hc]; exact r.hk) r.hl (hl i)
  let g : HorizontalCoordinates ι → MvPowerSeries (Option σ) K :=
    Sum.elim (fun ij => f ij.1 ij.2) (jetULift ∘ r.w)
  refine ⟨g,fun i => rfl,fun ij => hf ij.1 ij.2,along,?_⟩
  have h : g ∘ Sum.inr = jetULift ∘ r.w := rfl
  apply jetEval_horizontalField φ r.polyα r.polyβ r.polyC r.polyK (baseReciprocal Δ) g
  · change pderiv none (jetULift (σ := σ) (r.w false)) = 1
    rw [r.x,jetULift_X,pderiv_X_self]
  · exact r.dw
  · intro i
    rw [h,r.hα,r.hβ,r.hK]
    exact dx i
  · intro i
    rw [h,r.hα,r.hβ,r.hC,← hc i]
    exact dy i
  · intro i
    rw [h,r.hα,r.hβ]
    change pderiv none (f i 2) = _
    rw [db i]
    have e : jetULift (σ := σ) r.l * 2 = jetULift r.β := by
      rw [mul_comm,← map_ofNat (jetULift (σ := σ)) 2,← map_mul,r.hl]
    have e' : (2 : MvPowerSeries (Option σ) K) * C (φ (2:F)⁻¹) = 1 := by
      rw [← map_ofNat C 2,← map_mul,← map_ofNat φ 2,← map_mul,mul_inv_cancel₀
        (by norm_num : (2:F) ≠ 0),map_one,map_one]
    change _ = (jetULift r.β * f i 0 - jetULift r.α) * f i 2 -
      jetULift r.β * f i 1 * C (φ (2:F)⁻¹)
    rw [← e]
    linear_combination jetULift r.l * f i 1 * e'

end Q484.CrystalFull
