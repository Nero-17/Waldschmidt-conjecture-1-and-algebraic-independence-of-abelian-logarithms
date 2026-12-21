import Q484.CrystalFull.JetModelInterpolate

namespace Q484.CrystalFull
open Q484.Crystal
variable {I F K : Type*} [Finite I] [Field F] [NormedField K]

theorem jetModelSharedParameter_aux (φ : F →+* K) (E₀ : WeierstrassCurve F)
    (E : I → WeierstrassCurve F)
    (close : ∀ i k, ‖φ (jetModelCoeffs (E i) k) - φ (jetModelCoeffs E₀ k)‖ < 1)
    (w : F) (hw : w ≠ 0) (hsmall : ‖φ w‖ < 1) :
    ∃ u : F, u ≠ 0 ∧ ‖φ u‖ < 1 ∧
      (∀ i k, ‖φ (jetModelCoeffs (E i) k) - φ (jetModelCoeffs E₀ k)‖ ≤ ‖φ u‖) ∧
      ((∃ i k, u = jetModelCoeffs (E i) k - jetModelCoeffs E₀ k) ∨
       (u = w ∧ ∀ i k, jetModelCoeffs (E i) k = jetModelCoeffs E₀ k)) := by
  classical
  letI := Fintype.ofFinite I
  by_cases h : ∃ i k, jetModelCoeffs (E i) k ≠ jetModelCoeffs E₀ k
  · obtain ⟨i,k,hik⟩ := h
    let s : Finset (I × Fin 5) :=
      Finset.univ.filter fun p => jetModelCoeffs (E p.1) p.2 ≠ jetModelCoeffs E₀ p.2
    have hs : s.Nonempty := ⟨(i,k),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hik⟩⟩
    obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image s
      (fun q => ‖φ (jetModelCoeffs (E q.1) q.2) - φ (jetModelCoeffs E₀ q.2)‖) hs
    refine ⟨_,sub_ne_zero.mpr (Finset.mem_filter.mp hp).2,?_,?_,Or.inl ⟨p.1,p.2,rfl⟩⟩
    · rw [map_sub]
      exact close _ _
    intro j l
    by_cases e : jetModelCoeffs (E j) l = jetModelCoeffs E₀ l
    · rw [e,sub_self,norm_zero]
      exact norm_nonneg _
    rw [map_sub]
    exact hmax (j,l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  · push Not at h
    refine ⟨w,hw,hsmall,?_,Or.inr ⟨rfl,h⟩⟩
    intro i k
    rw [h i k,sub_self,norm_zero]
    exact norm_nonneg _

theorem jetModelSharedParameter [CharZero F] [IsUltrametricDist K]
    (φ : F →+* K) (E₀ : WeierstrassCurve F) (E : I → WeierstrassCurve F)
    (h₀ : ∀ k, ‖φ (jetModelCoeffs E₀ k)‖ ≤ 1)
    (close : ∀ i k, ‖φ (jetModelCoeffs (E i) k) - φ (jetModelCoeffs E₀ k)‖ < 1)
    {ℓ : ℕ} (hp : ℓ.Prime) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ)) :
    ∃ u : F, u ≠ 0 ∧ ‖φ u‖ < 1 ∧
      (∀ i k, ‖φ (jetModelCoeffs (E i) k) - φ (jetModelCoeffs E₀ k)‖ ≤ ‖φ u‖) ∧
      ((∃ i k, u = jetModelCoeffs (E i) k - jetModelCoeffs E₀ k) ∨
       (u = (ℓ:F) ∧ ∀ i k, jetModelCoeffs (E i) k = jetModelCoeffs E₀ k)) ∧
      ∃ (c : Fin 5 → traceTransportBall K) (d : I → Fin 5 → traceTransportBall K),
      φ ∘ jetModelCoeffs E₀ = (traceTransportBall K).subtype ∘ c ∧
      ∀ i, (∀ k, ‖φ (jetModelSlope E₀ (E i) u k)‖ ≤ 1) ∧
        φ ∘ jetModelSlope E₀ (E i) u = (traceTransportBall K).subtype ∘ d i ∧
        (jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ (E i) u)).map
          (Polynomial.evalRingHom 0) = E₀ ∧
        (jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ (E i) u)).map
          (Polynomial.evalRingHom u) = E i := by
  have small : ‖φ (ℓ:F)‖ < 1 := by
    rw [map_natCast,hπ]
    exact div_lt_self one_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨u,hu,hsmall,hd,choice⟩ := jetModelSharedParameter_aux φ E₀ E close
    (ℓ:F) (Nat.cast_ne_zero.mpr hp.ne_zero) small
  have bound (i : I) := jetModelSlope_integral φ E₀ (E i) u hu (hd i)
  refine ⟨u,hu,hsmall,hd,choice,fun k => ⟨_,h₀ k⟩,fun i k => ⟨_,bound i k⟩,rfl,?_⟩
  intro i
  exact ⟨bound i,rfl,jetModelInterpolate_center E₀ (E i) u,
    jetModelInterpolate_endpoint E₀ (E i) u hu⟩

end Q484.CrystalFull
