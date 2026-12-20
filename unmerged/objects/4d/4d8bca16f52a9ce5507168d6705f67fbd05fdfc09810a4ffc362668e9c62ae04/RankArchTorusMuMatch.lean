import Q484.HeightFull.RankArchTorusDiskMu
import Q484.HeightDisk.TranslateJet
namespace Q484.Height
open scoped Classical
open Q484.HeightDisk Q484.Crystal Q484.HeightFull PowerSeries Q484.HeightGrid
variable {A F L B T G : Type} [AddCommGroup A] [Field F] [NontriviallyNormedField L]
  [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
  [AddCommGroup B] [AddCommGroup T] [AddCommGroup G]
  {τ : F →+* ℂ} {g₂ : F} {x y : A → F} {S : ℂ → ℂ} {lg : A → ℂ}
set_option maxHeartbeats 2200000
theorem rankArchTorusMuMatch (d : MarkedArchSigmaData τ g₂ x y S lg)
    (D : SigmaExtension A F)
    (realize : ∀ u v w, τ ((D.μ u v w).toMul : F) = sigmaMultiply S (lg u) (lg v) (lg w))
    (σ : F →+* L) (φ : B →+ A) (b : B) (p : T →+ B) (lift : G →+ T)
    (good : G → Prop) (R a : G) (mark : φ b ≠ 0)
    (nz : ∀ a, good a → φ (p (lift a)) ≠ 0)
    (away : ∀ a, good a → φ (p (lift a)) + φ b ≠ 0)
    (ha : good a) (hra : good (R+a))
    (hR : φ (p (lift R)) ≠ 0) (hRb : φ (p (lift R)) + φ b ≠ 0)
    (prime : ℕ) [Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]
    (E : WeierstrassCurve L) [E.IsElliptic] (W Z : PowerSeries L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (PowerSeries.X*Z) = PowerSeries.subst (PowerSeries.X*Z) (longField E W))
    (H : AddSubgroup E.toAffine.Point) (e : parameterDisk prime L ≃+ H)
    (he : ∀ q : parameterDisk prime L, (e q).val = longGroupPoint E W Z q.val)
    (z q : L) (hz : ‖z‖ ≤ ((prime:ℝ)^6)⁻¹) (hq : ‖q‖ ≤ ((prime:ℝ)^6)⁻¹)
    (P : A →+ E.toAffine.Point) (inj : Function.Injective P)
    (ez : P (φ (p (lift R))) = (e ⟨z,hz⟩).val) (eq : P (φ b) = (e ⟨q,hq⟩).val)
    (hg : σ g₂ = E.c₄/12)
    (hx : ∀ u, u ≠ 0 → σ (x u) = affineCoords E.toAffine (P u) false + E.b₂/12)
    (hy : ∀ u, u ≠ 0 → σ (y u) = 2*affineCoords E.toAffine (P u) true +
      E.a₁*affineCoords E.toAffine (P u) false + E.a₃)
    (nz₀ : z ≠ 0) (nq : q ≠ 0) (B₀ : ℕ → L)
    (shift : jetShiftB B₀ (z+q) 0 0 = B₀ 0 + 0 - longL E W Z (z+q) -
      longDiskSlope E (P (φ (p (lift a)))) (longGroupPoint E W Z (z+q))) :
    let M := longX W⁻¹ Z E.b₂
    let m := -(hValue (zetaSeries M) z/z+hValue (zetaSeries M) q/q+jetShiftB B₀ (z+q) 0 0-B₀ 0)
    σ ((D.μ (φ (p (lift R))) (φ (p (lift a))) (φ b)).toMul : F) = (-m)⁻¹ := by
  have h : φ (p (lift a)) + φ (p (lift R)) = φ (p (lift (R+a))) := by
    rw [map_add lift,map_add p,map_add φ,add_comm]
  exact rankArchTorusLongMu d D realize σ _ _ _ (nz a ha) hR mark
    (by rw [h]; exact nz _ hra) hRb (away a ha) (by rw [h]; exact away _ hra)
    prime E W Z h1 h2 h3 h4 h6 hw hflow H e he ⟨z,hz⟩ ⟨q,hq⟩ P inj ez eq hg hx hy
    nz₀ nq (B₀ 0) (jetShiftB B₀ (z+q) 0 0) shift
#print axioms rankArchTorusMuMatch
end Q484.Height

