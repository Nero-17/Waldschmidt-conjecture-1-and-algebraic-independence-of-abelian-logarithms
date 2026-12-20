import Q484.ChartPhysical.MixedFullTaylor

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology
namespace Q484.ChartPhysical
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.PositiveSection MvPolynomial
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false

variable {K F : Type} [Field K] [Algebra K ℂ] [Field F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {σ : Type} [Fintype σ] {n dim : ℕ}
    {T : Type} {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
local notation "Σ₀" => Unit ⊕ (Option (Fin dim) × σ)

theorem mixedFullField_X (e : Fin dim ≃ Fin n ⊕ T) (P : Fin n → σ → MvPolynomial σ K)
    (i : Fin dim) (j : Σ₀) :
    zeroWordD (mixedFullField (F := F) e P) i (X j) = mixedFullField (F := F) e P i j := by
  rw [zeroWordD_apply, Finset.sum_eq_single j, pderiv_X_self, mul_one]
  · intro b _ hb
    rw [pderiv_X_of_ne (Ne.symm hb), mul_zero]
  · simp

theorem mixedFullTaylor_of_field
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (e : Fin dim ≃ Fin n ⊕ T)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hΔ : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (Δ i s) y.toMul.left hy)
    (P : Fin n → σ → MvPolynomial σ K)
    (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P i j) = Δ i (C.coord j))
    (ψ : F →ₐ[K] ℂ) (q : MvPolynomial Σ₀ F) :
    mixedFullTaylor (E := E) exp t C e ψ.toRingHom q
      (nodeDerivativePolynomial (zeroWordD (mixedFullField (F := F) e P)) q) := by
  letI := (sectionConstants C).toAlgebra
  letI : Fintype T := Fintype.ofInjective (fun x : T => e.symm (.inr x))
    (fun _ _ h => Sum.inr.inj (e.symm.injective h))
  intro s Y hy
  let proj : (Fin dim → ℂ) →L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi (fun r => ContinuousLinearMap.proj (e.symm (.inl r)))
  let z := fun w : Fin dim → ℂ => Sum.elim (fun _ : Unit => s)
    (fun ji : Option (Fin dim) × σ => sectionAt C (C.coord ji.2)
      (Y ji.1 + exp (t.symm (if ji.1 = none then proj w else 0))))
  refine nodeDerivativeFamily ψ.toRingHom (zeroWordD (mixedFullField (F := F) e P)) z ?_ ?_ q
  · rintro (⟨⟩ | ⟨(_ | l),j⟩)
    · exact analyticAt_const
    · have h := sectionAt_analytic C hexp t _ (hy none) (C.coord j)
      rw [← proj.map_zero] at h
      exact h.comp (proj.analyticAt 0)
    · simp only [z, Sum.elim_inr, reduceCtorEq, if_false]
      exact analyticAt_const
  intro v
  rintro (⟨⟩ | ⟨(_ | l),j⟩)
  · filter_upwards with a
    simp only [mixedFullField_X, mixedFullField, map_zero, mul_zero, Finset.sum_const_zero]
    exact hasDerivAt_const a s
  · let w := proj v
    have ht : Tendsto (fun a : ℂ => a • w) (𝓝 0) (𝓝 0) := by
      simpa using! (continuous_id.smul continuous_const :
        Continuous (fun a : ℂ => a • w)).continuousAt (x := 0) |>.tendsto
    obtain ⟨_,_,he,_⟩ := translatedSection C (Y none) (hy none) 0 hexp t
    filter_upwards [ht.eventually he, sectionAt_directional C hexp t _ (hy none) Δ hΔ w (C.coord j)]
      with a ha hd
    let u := Y none + exp (t.symm (a • w))
    have hu : u.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U := ha.1
    have hev := nodeSection_eval C ψ u hu (z (a • v)) (fun _ => rfl)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
    simp only [mixedFullField_X, mixedFullField, Equiv.apply_symm_apply, Sum.elim_inl,
      Sum.elim_inr, map_zero, mul_zero, Finset.sum_const_zero, add_zero, hev, hP, sectionRing_apply]
    have hv (i : Fin n) : sectionValue C.U (Δ i (C.coord j)) u.toMul.left hu =
        sectionAt C (Δ i (C.coord j)) u := by rw [sectionAt, dite_eq_left hu]
    simp only [hv]
    exact hd
  · filter_upwards with a
    simp only [mixedFullField_X, mixedFullField, map_zero, mul_zero, Finset.sum_const_zero]
    exact hasDerivAt_const a (sectionAt C (C.coord j) (Y (some l) + exp (t.symm 0)))

#print axioms mixedFullTaylor_of_field
end Q484.ChartPhysical
