import Q484.CrystalFull.TransportUnramifiedComplete
import Q484.CrystalFull.TransportUnramifiedRoot
import Q484.CrystalFull.TransportUnramifiedFinite
import Q484.CrystalFull.TransportUnramifiedRing
namespace Q484.Crystal
open IsLocalRing Polynomial
set_option maxHeartbeats 1300000

theorem transport_unramified_subring (p : ℕ) [Fact p.Prime] {B : Type}
    [CommRing B] [IsDomain B] [IsLocalRing B] [HenselianRing B (maximalIdeal B)]
    [Algebra ℤ_[p] B] [Module.IsTorsionFree ℤ_[p] B]
    (k : Subfield (ResidueField B)) [Finite k] [CharP k p] :
    ∃ S : Subalgebra ℤ_[p] B, Module.Finite ℤ_[p] S ∧ Module.Free ℤ_[p] S ∧
      IsAdicComplete (Ideal.span {(p:S)}) S ∧ ∃ δ : S →+* k, Function.Surjective δ ∧
      RingHom.ker δ = Ideal.span {(p:S)} ∧ ∀ z, k.subtype (δ z) = residue B z.val := by
  letI : Algebra (ZMod p) k := ZMod.algebra _ _
  obtain ⟨a,ha⟩ := transport_unramified_generator p k
  obtain ⟨x,F,hx,hm,hF,hroot⟩ := transport_unramified_root (p:=p) k.subtype a
  obtain ⟨hfin,hfree⟩ := transport_unramified_finite (p:=p) x ⟨F,hm,hroot⟩
  exact ⟨(aeval (R:=ℤ_[p]) x).range,hfin,hfree,transport_unramified_complete p _,
    transport_unramified_ring k a x hx F hF hroot ha⟩
#print axioms transport_unramified_subring
end Q484.Crystal
