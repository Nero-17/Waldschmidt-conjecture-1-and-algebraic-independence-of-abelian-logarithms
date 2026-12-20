import Q484.MixedSlots.ThreeGridPlaceCompleteN7
namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull
theorem threeGridPlaceFamilyN7 {I K F : Type} [Fintype I] [Field K] [NormedField F]
    [IsUltrametricDist F] (W : I → WeierstrassCurve.Affine K)
    (H₀ : I → WeierstrassCurve (traceTransportBall F)) (ι : K →+* F)
    (close : ∀ i l, ‖ι (jetModelCoeffs (W i) l) - (jetModelCoeffs (H₀ i) l).val‖ < 1) :
    ∃ (u : F) (δ : I → Fin 5 → traceTransportBall F), ‖u‖ < 1 ∧
      ∀ (H : Type) [Field H] [Algebra K H] (φ : F →+* H),
        (∀ x, φ (ι x) = algebraMap K H x) → ∀ i,
        (W i).baseChange H =
          (jetModelFive ((traceTransportBall F).subtype ∘ jetModelCoeffs (H₀ i))
            ((traceTransportBall F).subtype ∘ δ i)).map
            ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ)) := by
  classical
  let d := fun i l => ι (jetModelCoeffs (W i) l) - (jetModelCoeffs (H₀ i) l).val
  obtain ⟨u,hu,bound⟩ : ∃ u : F, ‖u‖ < 1 ∧ ∀ i l, ‖d i l‖ ≤ ‖u‖ := by
    cases isEmpty_or_nonempty I with
    | inl h => exact ⟨0,by simp,fun i => (h.false i).elim⟩
    | inr h =>
      letI : Nonempty I := h
      obtain ⟨m,_,hm⟩ := Finset.exists_max_image (Finset.univ : Finset (I × Fin 5))
        (fun k => ‖d k.1 k.2‖) Finset.univ_nonempty
      exact ⟨d m.1 m.2,close _ _,fun i l => hm (i,l) (Finset.mem_univ _)⟩
  let δ : I → Fin 5 → traceTransportBall F := fun i l => ⟨d i l / u,by
    change ‖d i l / u‖ ≤ 1
    rw [norm_div]
    by_cases h : u = 0
    · simp [h]
    exact (div_le_one (norm_pos_iff.mpr h)).mpr (bound i l)⟩
  refine ⟨u,δ,hu,?_⟩
  intro H _ _ φ compat i
  have coeff (l : Fin 5) :
      algebraMap K H (jetModelCoeffs (W i) l) =
        φ ((jetModelCoeffs (H₀ i) l).val) + φ (δ i l).val * φ u := by
    rw [← compat,← map_mul,← map_add]
    apply congrArg φ
    have mul : u * (δ i l).val = d i l := by
      change u * (d i l / u) = d i l
      by_cases h : u = 0
      · have z : d i l = 0 := norm_le_zero_iff.mp (by simpa [h] using bound i l)
        simp [h,z]
      rw [mul_comm,div_mul_cancel₀ _ h]
    rw [mul_comm _ _,mul]
    unfold d
    ring
  change (W i).map (algebraMap K H) = _
  ext1 <;> simp [WeierstrassCurve.map, jetModelFive, RingHom.comp_apply, Function.comp_apply]
  · exact coeff 0
  · exact coeff 1
  · exact coeff 2
  · exact coeff 3
  · exact coeff 4
#print axioms threeGridPlaceFamilyN7
end Q484.ChartPhysical


