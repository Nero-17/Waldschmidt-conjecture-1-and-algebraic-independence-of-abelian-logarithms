import Q484.CrystalFull.JetHeightMap
import Q484.CrystalFull.JetHeightFamily

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth

set_option maxHeartbeats 1100000 in
theorem jetStandardTransport_extension (ι : Type*) [Fintype ι]
    {F : Type*} [Field F] [NumberField F] (A B : Polynomial F) (u : F) :
    ∃ d r k : ℕ, ∃ L : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ L ∧
      ∀ (K : Type*) [Field K] [CharZero K] (j : F →+* K)
      (f : MvPolynomial (ι × Fin 3) K) (b : ℕ), 0 < b →
      C (b : K) * f ∈ jetIntegral _ (integralClosure ℤ K).toSubring →
      ∀ H : ℕ,
      let N := f.totalDegree + H*k
      let den := r^N * (H.factorial*d^H*b)
      let Q := jetStandardTransport (A.map j) (B.map j) f (j u) H
      0 < den ∧ Q.totalDegree ≤ N ∧
        C (den : K) * Q ∈ jetIntegral _ (integralClosure ℤ K).toSubring ∧
        ∀ φ : K →+* ℂ, simplexMass (MvPolynomial.map φ Q) ≤
          (((H : ℝ)+1) * (max 1 (‖(φ.comp j) u‖ *
            ((Fintype.card (HorizontalCoordinates ι) : ℝ)*L*(N : ℝ))))^H *
            simplexMass (MvPolynomial.map φ f)) *
            max 1 ‖(φ.comp j) ((A^3-27*B^2).eval 0)⁻¹‖ ^ N := by
  obtain ⟨d,r,hd,hr,hw,h⟩ := jetField_fixed (jetStandardField ι A B) u (A^3-27*B^2)
  obtain ⟨k,L,hL,hk,hD⟩ := jetField_generator_bounds (jetStandardField ι A B)
  refine ⟨d,r,k,L,hd,hr,hL,?_⟩
  intro K _ _ j f b hb hf H
  have eval0 (p : Polynomial F) : (p.map j).eval 0 = j (p.eval 0) := by
    rw [← map_zero j,Polynomial.eval_map_apply]
  have ev : ((A.map j)^3-27*(B.map j)^2).eval 0 = j ((A^3-27*B^2).eval 0) := by
    rw [← eval0]
    simp [Polynomial.map_ofNat]
  have hw' : (r:K) * (((A.map j)^3-27*(B.map j)^2).eval 0)⁻¹ ∈
      (integralClosure ℤ K).toSubring := by
    rw [ev,← map_inv₀,← map_natCast j,← map_mul]
    exact IsIntegral.map j.toIntAlgHom (show IsIntegral ℤ _ from hw)
  have hi (i : HorizontalCoordinates ι) : C ((d:K)*j u) *
      jetStandardField ι (A.map j) (B.map j) (X i) ∈
      jetIntegral _ (integralClosure ℤ K).toSubring := by
    have t := jetIntegral_map j (h i)
    rw [map_mul,map_C,map_mul,map_natCast,jetStandardField_map_X] at t
    exact t
  have hk' (i : HorizontalCoordinates ι) :
      (jetStandardField ι (A.map j) (B.map j) (X i)).totalDegree ≤ 1+k := by
    rw [← jetStandardField_map_X]
    unfold totalDegree
    rw [support_map_of_injective _ j.injective]
    exact hk i
  have e := centralTransport_joint (integralClosure ℤ K).toSubring
    ((A.map j)^3-27*(B.map j)^2) (jetStandardField ι (A.map j) (B.map j))
    (j u) b d r hb hd hr hw' hi (rename Sum.inl f) (jetRename_integral _ _ _ hf) H k hk'
  dsimp only at e
  rw [jetRename_degree] at e
  refine ⟨e.1,e.2.1,e.2.2.1,?_⟩
  intro φ
  have t := e.2.2.2 φ L hL (fun i => by
    rw [← jetStandardField_map_X,MvPolynomial.map_map]
    exact hD (φ.comp j) i)
  rw [jetRename_mass,ev,← map_inv₀ j] at t
  exact t

end Q484.CrystalFull
