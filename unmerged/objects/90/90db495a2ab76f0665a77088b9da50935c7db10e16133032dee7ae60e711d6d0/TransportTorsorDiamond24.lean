import Q484.CrystalFull.TransportTorsorAtLevel23
namespace Q484.Crystal
open Q484.CrystalFull
universe u

theorem transport_reference_diamond24 {O R k : Type u} [CommRing O] [CommRing R]
    [CommRing k] (ρ : O →+* R) (π : O →+* k) (hπ : Function.Surjective π)
    (p n : ℕ) (hk : RingHom.ker π = Ideal.span {(p : O)})
    (hn : (p : R)^(n+1) = 0) :
    let I := Ideal.span {(p : R)}
    ∃ f : k →+* R ⧸ I,
      (∀ z, f (π z) = Ideal.Quotient.mk I (ρ z)) ∧
      Function.Surjective (Ideal.Quotient.mk I) ∧
      (∀ z, Ideal.Quotient.mk I z = 0 → IsNilpotent z) ∧
      RingHom.ker (Ideal.Quotient.mk I) ≤ I := by
  let I := Ideal.span {(p : R)}
  let g := (Ideal.Quotient.mk I).comp (ρ)
  have h : RingHom.ker π ≤ RingHom.ker g := by
    rw [hk, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change Ideal.Quotient.mk I (ρ (p : O)) = 0
    rw [map_natCast, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let e := RingHom.quotientKerEquivOfSurjective π hπ
  let t := Ideal.Quotient.lift (RingHom.ker π) g (fun _ hx => h hx)
  refine ⟨t.comp e.symm.toRingHom, ?_, Ideal.Quotient.mk_surjective, ?_, ?_⟩
  · intro z
    change t (e.symm (e (Ideal.Quotient.mk (RingHom.ker π) z))) = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  · intro z hz
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hz)
    exact ⟨n+1, by rw [ha, mul_pow, hn, zero_mul]⟩
  · intro z hz
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hz
#print axioms transport_reference_diamond24

theorem transport_reference_ball_diamond24 {K O k : Type u}
    [NormedField K] [IsUltrametricDist K] [CharZero K] [CommRing O] [Field k]
    (π : O →+* k) (hπ : Function.Surjective π)
    (p n : ℕ) (hk : RingHom.ker π = Ideal.span {(p : O)})
    (f : O →+* traceTransportBall K) :
    let J := (Ideal.span {(p : traceTransportBall K)})^(n+1)
    let R := traceTransportBall K ⧸ J
    let I := Ideal.span {(p : R)}
    (p : R)^(n+1) = 0 ∧
    ∃ t : k →+* R ⧸ I,
      (∀ z, t (π z) = Ideal.Quotient.mk I (Ideal.Quotient.mk J (f z))) ∧
      Function.Surjective (Ideal.Quotient.mk I) ∧
      (∀ z, Ideal.Quotient.mk I z = 0 → IsNilpotent z) ∧
      RingHom.ker (Ideal.Quotient.mk I) ≤ I := by
  let J := (Ideal.span {(p : traceTransportBall K)})^(n+1)
  let R := traceTransportBall K ⧸ J
  have hn : (p : R)^(n+1) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk J) p, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) _
  exact ⟨hn, transport_reference_diamond24 ((Ideal.Quotient.mk J).comp f) π hπ p n hk hn⟩
#print axioms transport_reference_ball_diamond24
end Q484.Crystal
