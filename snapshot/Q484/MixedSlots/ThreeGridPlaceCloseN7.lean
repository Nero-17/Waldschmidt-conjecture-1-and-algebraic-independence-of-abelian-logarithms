import Q484.MixedSlots.ThreeGridPlaceFamilyN7
namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull IsLocalRing

theorem threeGridPlaceCloseN7 {I K F : Type} [Fintype I] [Field K] [NormedField F]
    [IsUltrametricDist F] [IsLocalRing (traceTransportBall F)]
    (W : I → WeierstrassCurve.Affine K)
    (H₀ : I → WeierstrassCurve (traceTransportBall F)) (ι : K →+* F)
    (diff : ∀ i l, ∃ x : traceTransportBall F, x ∈ maximalIdeal (traceTransportBall F) ∧
      x.val = ι (jetModelCoeffs (W i) l) - (jetModelCoeffs (H₀ i) l).val) :
    ∃ (u : F) (δ : I → Fin 5 → traceTransportBall F), ‖u‖ < 1 ∧
      ∀ (H : Type) [Field H] [Algebra K H] (φ : F →+* H),
        (∀ x, φ (ι x) = algebraMap K H x) → ∀ i,
        (W i).baseChange H =
          (jetModelFive ((traceTransportBall F).subtype ∘ jetModelCoeffs (H₀ i))
            ((traceTransportBall F).subtype ∘ δ i)).map
            ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ)) := by
  apply threeGridPlaceFamilyN7 W H₀ ι
  intro i l
  obtain ⟨x,hx,he⟩ := diff i l
  rw [← he]
  by_contra! h
  have one : ‖x.val‖ = 1 := le_antisymm x.property h
  have nz : x.val ≠ 0 := norm_pos_iff.mp (by rw [one]; exact zero_lt_one)
  let y : traceTransportBall F := ⟨x.val⁻¹,by
    change ‖x.val⁻¹‖ ≤ 1
    rw [norm_inv,one,inv_one]⟩
  have unit : IsUnit x := ⟨⟨x,y,Subtype.ext (mul_inv_cancel₀ nz),
    Subtype.ext (inv_mul_cancel₀ nz)⟩,rfl⟩
  exact (show ¬ IsUnit x from hx) unit

#print axioms threeGridPlaceCloseN7
end Q484.ChartPhysical
