import Q484.HeightFull.DivisionScaledLabel

namespace Q484.Height
noncomputable section
variable {E Γ I : Type} [AddCommGroup E] [Group Γ] [DistribMulAction Γ E]
  [LinearOrder I] (N : ℕ) [NeZero N] (P Q : E) (hQ : N • Q = P)
  (fixed : ∀ g : Γ, g • P = P) (b : killedBy N E ≃+ TorsionCoords I N)

theorem physical_nsmul_column (n a : ℤ) (v : TorsionCoords I N) (g : Γ) :
    g • (n • (a • Q + (b.symm v).val)) =
      n • (a • Q + (b.symm (columnLinear N P Q hQ fixed b g ((a : ZMod N),v)).2).val) := by
  have h := scaledColumnLinear_physical N P Q hQ fixed b n a (n • b.symm v) g
  rw [map_zsmul,b.apply_symm_apply] at h
  have he := scaledColumnLinear_marked_intertwine N P Q hQ fixed b n g ((a : ZMod N),v)
  dsimp only at he
  rw [he] at h
  dsimp only at h
  rw [map_zsmul] at h
  rw [smul_add n,smul_add n,smul_comm n a]
  exact h

include hQ in
theorem physical_nsmul_fibre (n a : ℤ) (v : TorsionCoords I N) :
    N • (n • (a • Q + (b.symm v).val)) = a • (n • P) := by
  rw [smul_add n,smul_comm n a]
  exact scaled_label_fibre N P Q hQ n a (n • b.symm v)

#print axioms physical_nsmul_column
end
end Q484.Height
