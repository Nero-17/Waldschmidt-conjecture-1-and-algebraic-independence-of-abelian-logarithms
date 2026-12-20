import Q484.MixedSlots.ThreeGridPlaceCompleteN7
namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull
theorem threeGridPlaceModelN7 {K F H : Type} [Field K] [NormedField F] [IsUltrametricDist F]
    [Field H] [Algebra K H] (W : WeierstrassCurve.Affine K)
    (H₀ : WeierstrassCurve (traceTransportBall F)) (ι : K →+* F) (φ : F →+* H)
    (compat : ∀ x, φ (ι x) = algebraMap K H x)
    (close : ∀ l, ‖ι (jetModelCoeffs W l) - (jetModelCoeffs H₀ l).val‖ < 1) :
    ∃ (u : F) (δ : Fin 5 → traceTransportBall F), ‖u‖ < 1 ∧
      W.baseChange H =
        (jetModelFive ((traceTransportBall F).subtype ∘ jetModelCoeffs H₀)
          ((traceTransportBall F).subtype ∘ δ)).map
          ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ)) := by
  let d := fun l => ι (jetModelCoeffs W l) - (jetModelCoeffs H₀ l).val
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ (fun l => ‖d l‖) Finset.univ_nonempty
  have bound (l : Fin 5) : ‖d l‖ ≤ ‖d m‖ := hm l (Finset.mem_univ l)
  let δ : Fin 5 → traceTransportBall F := fun l => ⟨d l / d m,by
    change ‖d l / d m‖ ≤ 1
    rw [norm_div]
    by_cases h : d m = 0
    · simp [h]
    exact (div_le_one (norm_pos_iff.mpr h)).mpr (bound l)⟩
  refine ⟨d m,δ,close m,?_⟩
  have coeff (l : Fin 5) :
      algebraMap K H (jetModelCoeffs W l) =
        φ ((jetModelCoeffs H₀ l).val) + φ (d m) * φ (δ l).val := by
    rw [← compat,← map_mul,← map_add]
    apply congrArg φ
    have mul : d m * (δ l).val = d l := by
      change d m * (d l / d m) = d l
      by_cases h : d m = 0
      · have z : d l = 0 := norm_le_zero_iff.mp (by simpa [h] using bound l)
        simp [h,z]
      rw [mul_comm,div_mul_cancel₀ _ h]
    rw [mul]
    unfold d; ring
  change W.map (algebraMap K H) = _
  ext1 <;> simp [WeierstrassCurve.map, jetModelFive, RingHom.comp_apply,
    Polynomial.mapRingHom_apply, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
    Polynomial.map_X,  Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X, Function.comp_apply]
  · exact coeff 0
  · exact coeff 1
  · exact coeff 2
  · exact coeff 3
  · exact coeff 4
#print axioms threeGridPlaceModelN7
end Q484.ChartPhysical

