import Q484.Crystal.Unipotent

namespace Q484.MixedSlots
open Q484.Crystal

variable {G A K : Type} [Group G] [Group A] [Field K]

/-- The diagonal and shear lifts only require determinant one.
The commuting image may contain all CM factors at once. -/
private theorem threeShearWord
    (ρ : G →* (Matrix (Fin 2) (Fin 2) K)ˣ) (α : G →* A)
    (comm : ∀ g h, α g * α h = α h * α g)
    (lift : ∀ M : Matrix (Fin 2) (Fin 2) K, M.det = 1 → ∃ g, (ρ g).val = M)
    (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) (z : Fin 5 → K) :
    ∃ γ, (ρ γ).val = fiveShears z ∧ α γ = 1 := by
  have step (D B T : Matrix (Fin 2) (Fin 2) K) (hd : D.det = 1) (hb : B.det = 1)
      (e : D * B = T * (B * D)) : ∃ γ, (ρ γ).val = T ∧ α γ = 1 := by
    obtain ⟨g,hg⟩ := lift D hd
    obtain ⟨h,hh⟩ := lift B hb
    refine ⟨g*h*(h*g)⁻¹,?_,?_⟩
    · have he : (ρ (g*h)).val = T * (ρ (h*g)).val := by
        simp only [map_mul,Units.val_mul,hg,hh,e]
      rw [map_mul,map_inv,Units.val_mul,he,mul_assoc,Units.mul_inv,mul_one]
    · rw [map_mul,map_inv,map_mul,map_mul,comm g h,mul_inv_cancel]
  have up (x : K) : ∃ γ, (ρ γ).val = upperShear x ∧ α γ = 1 := by
    apply step !![2,0;0,(2:K)⁻¹] (upperShear (x/3))
    · simp [Matrix.det_fin_two,h₂]
    · simp [upperShear,Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [upperShear,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring
  have lo (x : K) : ∃ γ, (ρ γ).val = lowerShear x ∧ α γ = 1 := by
    apply step !![(2:K)⁻¹,0;0,2] (lowerShear (x/3))
    · simp [Matrix.det_fin_two,h₂]
    · simp [lowerShear,Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [lowerShear,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring
  obtain ⟨a,ha,ea⟩ := up (z 0)
  obtain ⟨b,hb,eb⟩ := lo (z 1)
  obtain ⟨c,hc,ec⟩ := up (z 2)
  obtain ⟨d,hd,ed⟩ := lo (z 3)
  obtain ⟨e,he,ee⟩ := up (z 4)
  exact ⟨a*b*c*d*e, by simp [fiveShears,ha,hb,hc,hd,he], by simp [ea,eb,ec,ed,ee]⟩

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem three_fiveShears_commutator (hℓ : 5 ≤ ℓ)
    (ρ : G →* (Matrix (Fin 2) (Fin 2) (ZMod ℓ))ˣ) (α : G →* A)
    (comm : ∀ g h, α g * α h = α h * α g)
    (lift : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod ℓ), M.det = 1 → ∃ g, (ρ g).val = M)
    (u : Fin 5 → ZMod ℓ) :
    ∃ γ, (ρ γ).val = fiveShears u ∧ α γ = 1 := by
  have nz (n : ℕ) (hn : 0 < n) (hlt : n < ℓ) : (n : ZMod ℓ) ≠ 0 := by
    intro h
    exact (not_le.mpr hlt) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff _ _).mp h))
  apply threeShearWord ρ α comm lift _ _ u
  · simpa using nz 2 (by decide) (by omega)
  · simpa using nz 3 (by decide) (by omega)

theorem three_fiveShears_fixed {B : Type} [Group B] (hℓ : 5 ≤ ℓ)
    (ρ : G →* (Matrix (Fin 2) (Fin 2) (ZMod ℓ))ˣ) (α : G →* A) (β : G →* B)
    (comm : ∀ g h, α g * α h = α h * α g)
    (lift : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod ℓ), M.det = 1 →
      ∃ g, (ρ g).val = M ∧ β g = 1)
    (u : Fin 5 → ZMod ℓ) :
    ∃ γ, (ρ γ).val = fiveShears u ∧ α γ = 1 ∧ β γ = 1 := by
  have h : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod ℓ), M.det = 1 →
      ∃ g : β.ker, ((ρ.comp β.ker.subtype) g).val = M := by
    intro M hM
    obtain ⟨g,hg,hβ⟩ := lift M hM
    exact ⟨⟨g,MonoidHom.mem_ker.mpr hβ⟩,hg⟩
  obtain ⟨γ,hγ,hα⟩ := three_fiveShears_commutator hℓ
    (ρ.comp β.ker.subtype) (α.comp β.ker.subtype) (fun g h => comm g.val h.val) h u
  exact ⟨γ.val,hγ,hα,MonoidHom.mem_ker.mp γ.property⟩

#print axioms three_fiveShears_commutator
#print axioms three_fiveShears_fixed
end Q484.MixedSlots
