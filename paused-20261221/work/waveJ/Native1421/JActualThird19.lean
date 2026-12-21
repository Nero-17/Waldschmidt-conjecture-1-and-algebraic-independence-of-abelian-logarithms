import JActualSecond19
namespace Q484.Native1421
theorem third19UnscaleDivisible {F T I J : Type*} [Field F] [CharZero F] [Field T] [Algebra F T]
    (q t : I → T) (g : J → T) 
    (h : ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → k ∣ m → AlgebraicIndependent F
      (Sum.elim (Sum.elim (fun i => algebraMap F T m * q i) t)
        (fun z => algebraMap F T ((m : F) ^ 2) * g z))) :
    AlgebraicIndependent F (Sum.elim (Sum.elim q t) g) := by
  obtain ⟨k,hk,hmul⟩ := h
  exact unscaleMarkedBlocks q t g (k : F) (Nat.cast_ne_zero.mpr hk.ne') (hmul k hk (dvd_refl k))
end Q484.Native1421
