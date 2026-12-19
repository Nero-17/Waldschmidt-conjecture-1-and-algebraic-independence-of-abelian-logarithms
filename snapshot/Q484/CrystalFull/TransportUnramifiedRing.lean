import Q484.CrystalFull.TransportUnramifiedKernel
import Q484.CrystalFull.TransportUnramifiedResidue
namespace Q484.Crystal
open IsLocalRing Polynomial Algebra
variable {p : ℕ} [Fact p.Prime] {B : Type} [CommRing B] [IsLocalRing B]
    [Algebra ℤ_[p] B]
set_option maxHeartbeats 1300000

theorem transport_unramified_ring (k : Subfield (ResidueField B))
    [CharP k p] [Algebra (ZMod p) k] (a : k) (x : B) (hx : residue B x = k.subtype a)
    (F : ℤ_[p][X]) (hF : F.map PadicInt.toZMod = minpoly (ZMod p) a)
    (hroot : aeval x F = 0) (gen : ∀ z : k, ∃ P : (ZMod p)[X], aeval a P = z) :
    ∃ δ : (aeval (R:=ℤ_[p]) x).range →+* k, Function.Surjective δ ∧
      RingHom.ker δ = Ideal.span {(p : (aeval (R:=ℤ_[p]) x).range)} ∧
      ∀ z, k.subtype (δ z) = residue B z.val := by
  let S := (aeval (R:=ℤ_[p]) x).range
  have mem (z : S) : residue B z.val ∈ k := by
    obtain ⟨P,hP⟩ := z.property
    change aeval x P = z.val at hP
    rw [← hP,transport_unramified_eval k.subtype a x hx]
    exact Subtype.property _
  let δ : S →+* k := ((residue B).comp S.val.toRingHom).codRestrict k mem
  have red (z : S) : k.subtype (δ z) = residue B z.val := rfl
  refine ⟨δ,?_,?_,red⟩
  · intro z
    obtain ⟨P,rfl⟩ := gen z
    obtain ⟨Q,rfl⟩ := Polynomial.map_surjective PadicInt.toZMod
      (fun z => ⟨(z.val:ℤ_[p]),by rw [map_natCast,ZMod.natCast_zmod_val]⟩) P
    exact ⟨⟨aeval x Q,Q,rfl⟩, k.subtype.injective (transport_unramified_eval k.subtype a x hx Q)⟩
  · apply le_antisymm
    · intro z hz
      obtain ⟨P,hP⟩ := z.property
      change aeval x P = z.val at hP
      have h : aeval a (P.map PadicInt.toZMod) = 0 := by
        apply k.subtype.injective
        rw [← transport_unramified_eval k.subtype a x hx,hP,← red,RingHom.mem_ker.mp hz]
      obtain ⟨Q,hQ⟩ := transport_unramified_kernel x a F hF hroot P h
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨aeval x Q,Q,rfl⟩,Subtype.ext ?_⟩
      change z.val = S.val (p:S) * aeval x Q
      rw [map_natCast,← hP,hQ]
    · rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_natCast,CharP.cast_eq_zero k p]
#print axioms transport_unramified_ring
end Q484.Crystal
