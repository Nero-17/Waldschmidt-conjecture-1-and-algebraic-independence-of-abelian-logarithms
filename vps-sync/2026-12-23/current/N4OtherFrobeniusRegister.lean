import Q484Recovery123Cond
import Q484.ExtensionsFull.Trace
import Q484.ExtensionsFull.Conj
import Mathlib.Analysis.Matrix.Normed

namespace Q484.ExtensionsFull
open Q484.Criterion Q484.TraceFull NumberField
open scoped Classical NumberField Matrix.Norms.Frobenius

variable {F H I : Type} [Field F] [NumberField F]
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {n m N ℓ A digits ρ : ℕ} {B budget ε : ℝ}

private theorem n4FrobSum {U V : Type} [Fintype U] [Fintype V]
    (x : Matrix U V F) (τ : F →ₐ[ℚ] ℂ) (y : Matrix U V ℂ)
    (h : ‖x.map τ - y‖ ≤ ε) :
    ∑ j : U × V, ‖τ (x j.1 j.2) - y j.1 j.2‖ ^ 2 ≤ ε ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow] at h
  rw [Fintype.sum_prod_type]
  simpa only [Real.rpow_two, Matrix.sub_apply, Matrix.map_apply] using
    (Real.sqrt_le_iff.mp h).2

private theorem n4FrobEntry {J : Type} [Fintype J] (u v : J → ℂ)
    (he : 0 ≤ ε) (hs : ∑ j, ‖u j - v j‖ ^ 2 ≤ ε ^ 2)
    (j : J) (z : ℂ) (hz : ‖v j - z‖ ≤ 0) : ‖u j - z‖ ≤ ε := by
  have one : ‖u j - v j‖ ^ 2 ≤ ∑ i, ‖u i - v i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖u i - v i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have gap : ‖u j - v j‖ ≤ ε := le_of_sq_le_sq (one.trans hs) he
  have tri := dist_triangle (u j) (v j) z
  simp only [dist_eq_norm] at tri
  exact tri.trans ((add_le_add gap hz).trans_eq (add_zero ε))

private theorem n4RegisterTransfer (x : SliceArray n m N ℓ F) (τ : F →ₐ[ℚ] ℂ)
    (y : SliceArray n m N ℓ ℂ) (he : 0 ≤ ε)
    (model : RegisterModel H I n m N ℓ A digits ρ B budget 0 y)
    (h : ∑ j : SliceSlot n m N ℓ, ‖τ (x j.1 j.2) - y j.1 j.2‖ ^ 2 ≤ ε ^ 2) :
    RegisterModel H I n m N ℓ A digits ρ B budget ε (x.map τ) := by
  obtain ⟨blocks,change,right,left,Z,hb,hc,hec,hr,hl,hz,eq⟩ := model
  refine ⟨blocks,change,right,left,Z,hb,hc,hec,hr,hl,?_,eq⟩
  intro r c
  exact n4FrobEntry (J := SliceSlot n m N ℓ)
    (fun j => τ (x j.1 j.2)) (fun j => y j.1 j.2) he h (r,c) (Z r c) (hz r c)

set_option maxHeartbeats 1800000 in
theorem n4OtherFrobeniusRegister [IsTotallyComplex F] (σ₀ : F →ₐ[ℚ] ℂ)
    (good : (F →ₐ[ℚ] ℂ) → Prop)
    (hother : ∀ σ, good σ → σ ≠ σ₀ ∧ σ ≠ conjEmbedding σ₀)
    (D a : ℝ) (x : SliceArray n m N ℓ F)
    (Y : (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ)
    (hw : D ^ (-a) * (Module.finrank ℚ F : ℝ) ≤ ((Finset.univ.filter good).card : ℝ))
    (he : 0 ≤ ε) (herr : ∀ τ, good τ → ‖x.map τ - Y τ‖ ≤ ε)
    (model : ∀ τ, good τ → RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y τ)) :
    ∃ s : Finset (F →ₐ[ℚ] ℂ), Disjoint s (s.image conjEmbedding) ∧
      D ^ (-a) * (Module.finrank ℚ F : ℝ) ≤ 2 * (s.card : ℝ) ∧
      ∀ σ ∈ s ∪ s.image conjEmbedding, σ ≠ σ₀ ∧ σ ≠ conjEmbedding σ₀ ∧
        RegisterModel H I n m N ℓ A digits ρ B budget ε (x.map σ) := by
  have free : ∀ σ, good σ → conjEmbedding σ ≠ σ := by
    intro σ _ h
    apply IsTotallyComplex.complexEmbedding_not_isReal σ.toRingHom
    apply ComplexEmbedding.isReal_iff.mpr
    exact RingHom.ext fun z => DFunLike.congr_fun h z
  let compressed := fun v : SliceSlot n m N ℓ → ℂ =>
    RegisterModel H I n m N ℓ A digits ρ B budget 0 (Matrix.of fun r c => v (r,c))
  obtain ⟨s,disj,weight,chosen⟩ := recovery123Cond (I := SliceSlot n m N ℓ)
    σ₀ good free hother D a ε (fun j => x j.1 j.2) (fun τ j => Y τ j.1 j.2)
    hw (fun τ ht => n4FrobSum x τ (Y τ) (herr τ ht)) compressed model
  let ok := fun σ : F →ₐ[ℚ] ℂ => σ ≠ σ₀ ∧ σ ≠ conjEmbedding σ₀ ∧
    RegisterModel H I n m N ℓ A digits ρ B budget ε (x.map σ)
  have pair (σ) (hs : σ ∈ s) : ok σ ∧ ok (conjEmbedding σ) := by
    obtain ⟨τ,ht,hn,hc,hn',hc',hm,hsq,_⟩ := chosen σ hs
    have orig := n4RegisterTransfer (H := H) (I := I) (A := A) (digits := digits)
      (ρ := ρ) (B := B) (budget := budget) x τ (Y τ) he hm hsq
    have both : ok τ ∧ ok (conjEmbedding τ) :=
      ⟨⟨hn,hc,orig⟩,hn',hc',registerModel_conj orig⟩
    rcases ht with rfl | ht
    · exact both
    · rw [ht,conjEmbedding_twice] at both
      exact both.symm
  refine ⟨s,disj,weight,?_⟩
  intro σ hs
  rcases Finset.mem_union.mp hs with h | h
  · exact (pair σ h).1
  · obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp h
    exact (pair τ hτ).2

#print axioms n4OtherFrobeniusRegister
end Q484.ExtensionsFull
