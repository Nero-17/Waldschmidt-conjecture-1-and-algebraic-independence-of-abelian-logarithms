import Q484.Crystal.TraceAtlasFaithful
import Q484.JointCrystal.Entry75GenericOmega
import Q484.Crystal.PDGen
import Q484.Crystal.TraceGenericFraction
namespace Q484.JointCrystal
open Q484.Crystal KaehlerDifferential
set_option maxHeartbeats 1800000
variable {F : Type*} [Field F] [CharZero F] (E : WeierstrassCurve F) [E.IsElliptic]
local notation "W" => E.toAffine
local notation "κ" => E.toAffine.FunctionField

theorem entry75OmegaSpan (w : KaehlerDifferential F κ) :
    ∃ c : κ, c • transportGenericForm W (1,0) = w := by
  let R := Algebra.adjoin F ({traceGenericX W,traceGenericY W} : Set κ)
  letI : IsFractionRing R κ := trace_generic_fraction W
  have gen (z : κ) : ∃ t ∈ R, IsUnit t ∧ z*t ∈ R := by
    obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective R z
    have hn : (b : κ) ≠ 0 := fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)
    exact ⟨b,b.property,isUnit_iff_ne_zero.mpr hn,by
      change (a : κ) / (b : κ) = z at he
      rw [← he,div_mul_cancel₀ _ hn]
      exact a.property⟩
  obtain ⟨hn,dx⟩ := entry75GenericOmega E
  obtain ⟨c,hc⟩ := pdGen_x W (trace_generic_nonsingular W).1 gen
    (isUnit_iff_ne_zero.mpr hn) w
  rw [← dx] at hc
  exact ⟨_, (mul_smul c _ _).trans hc⟩

#print axioms entry75OmegaSpan
end Q484.JointCrystal
