import Q484.CrystalFull.JetModelComplete
import Q484.CrystalFull.TransportUnramifiedSubring
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull
variable (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K]
set_option maxHeartbeats 1200000
noncomputable def transport_ball_inclusion :
    ℤ_[p] →+* traceTransportBall K :=
  ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict (traceTransportBall K)
    (fun a => by
      change ‖algebraMap ℚ_[p] K (a : ℚ_[p])‖ ≤ 1
      rw [norm_algebraMap']
      exact a.property)

noncomputable def transport_ball_algebra : Algebra ℤ_[p] (traceTransportBall K) :=
  (transport_ball_inclusion p K).toAlgebra

theorem transport_ball_torsion_free :
    letI := transport_ball_algebra p K
    Module.IsTorsionFree ℤ_[p] (traceTransportBall K) := by
  letI := transport_ball_algebra p K
  apply Module.isTorsionFree_iff_algebraMap_injective.mpr
  intro a b h
  apply Subtype.ext
  apply (algebraMap ℚ_[p] K).injective
  exact congrArg Subtype.val h

theorem transport_unramified_ball [CompleteSpace K] [IsLocalRing (traceTransportBall K)]
    (k : Subfield (ResidueField (traceTransportBall K))) [Finite k] [CharP k p] :
    letI := transport_ball_algebra p K
    ∃ S : Subalgebra ℤ_[p] (traceTransportBall K), Module.Finite ℤ_[p] S ∧
      Module.Free ℤ_[p] S ∧ IsAdicComplete (Ideal.span {(p:S)}) S ∧
      ∃ δ : S →+* k, Function.Surjective δ ∧ RingHom.ker δ = Ideal.span {(p:S)} ∧
        ∀ z, k.subtype (δ z) = residue (traceTransportBall K) z.val := by
  letI := transport_ball_algebra p K
  letI := transport_ball_torsion_free p K
  letI := jetModelComplete_henselian K
  exact transport_unramified_subring p k
#print axioms transport_unramified_ball
end Q484.Crystal
