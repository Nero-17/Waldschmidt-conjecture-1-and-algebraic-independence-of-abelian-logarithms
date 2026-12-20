import Q484.CrystalFull.TransportOpenBezoutNorm
import Q484.CrystalFull.JetModelUniversal
import Q484.Crystal.TraceTransportIntegralOrbit
namespace Q484.Crystal
open MvPowerSeries IsLocalRing Q484.CrystalFull
universe u
variable {K : Type u} [NormedField K] [IsUltrametricDist K]
local notation "B" => traceTransportBall K
variable {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] (traceTransportBall K)]
set_option maxHeartbeats 2000000

theorem transport_unramified_constant (R : Subalgebra ℤ_[p] B)
    (J₀ : WeierstrassCurve R)
    (hf : ∀ x, ‖((traceTransportBall K).subtype.comp R.val.toRingHom) x‖ ≤ 1) :
    (jetModelUniversal J₀).map (traceIntegralConstant ((traceTransportBall K).subtype.comp R.val.toRingHom) hf) =
      J₀.map R.val.toRingHom := by
  change ((jetModelUniversal J₀).map constantCoeff).map R.val.toRingHom = _
  rw [jetModelUniversal_zero]

theorem transport_unramified_start_data {U : Type u} [CommRing U] [IsLocalRing U]
    (α : U →+* B) [IsLocalHom α] (k : Subfield (ResidueField B))
    (R : Subalgebra ℤ_[p] B) (γ : R →+* k)
    (sur : Function.Surjective γ) (ker : RingHom.ker γ = Ideal.span {(p:R)})
    (red : ∀ z, k.subtype (γ z) = residue B z.val)
    (J₀ : WeierstrassCurve R)
    (hf : ∀ x, ‖((traceTransportBall K).subtype.comp R.val.toRingHom) x‖ ≤ 1) :
    let ρ := (ResidueField.map α).comp (residue U)
    let S := transportPreimage ρ k
    letI : Algebra S k := (transportPreimageMap ρ k).toAlgebra
    letI : Algebra R k := γ.toAlgebra
    let W := (jetModelUniversal J₀).map (traceIntegralConstant ((traceTransportBall K).subtype.comp R.val.toRingHom) hf)
    W = J₀.map R.val.toRingHom ∧
    Function.Surjective (algebraMap R k) ∧
    RingHom.ker (algebraMap R k) = Ideal.span {(p:R)} ∧
    (∀ (x : S) (y : R), algebraMap S k x = algebraMap R k y →
      ‖((α.comp S.subtype) x : K) - (R.val.toRingHom y : K)‖ < 1) := by
  letI : Algebra R k := γ.toAlgebra
  exact ⟨transport_unramified_constant R J₀ hf,sur,ker,transport_preimage_norm α k R.val.toRingHom red⟩
#print axioms transport_unramified_start_data
end Q484.Crystal


