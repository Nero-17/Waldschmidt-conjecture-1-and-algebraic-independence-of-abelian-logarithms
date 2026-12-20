import RegulatorPolarGram

namespace Q484.Height
open scoped TensorProduct
noncomputable section

variable {p : ℕ} [Fact p.Prime] {I G : Type} [AddCommGroup G]

def markedPolarTable (L : Type) [Field L] [Algebra ℚ_[p] L]
    (P : I → G) (H : G → ℚ_[p]) : Sym2 I → L :=
  Sym2.lift ⟨fun i j => algebraMap ℚ_[p] L (heightPolar H (P i) (P j)), by
    intro i j
    apply congrArg (algebraMap ℚ_[p] L)
    unfold heightPolar
    rw [add_comm (P i) (P j)]
    ring⟩

variable {L : Type} [Field L] [Algebra ℚ_[p] L]

@[simp] theorem markedPolarTable_mk (P : I → G) (H : G → ℚ_[p]) (i j : I) :
    markedPolarTable L P H s(i,j) =
      algebraMap ℚ_[p] L (heightPolar H (P i) (P j)) := rfl

variable [Fintype I] [DecidableEq I]

def markedPolarForm (h : Sym2 I → L) : LinearMap.BilinForm L (I → L) :=
  LinearMap.mk₂ L (fun x y : I → L => ∑ i, ∑ j, x i * y j * h s(i,j))
    (by intros; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (by intros; simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (by
      intros
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring)

@[simp] theorem markedPolarForm_entries (h : Sym2 I → L) (i j : I) :
    markedPolarForm h (Pi.single i 1) (Pi.single j 1) = h s(i,j) := by
  change (∑ u, ∑ v, (Pi.single i 1 : I → L) u * (Pi.single j 1 : I → L) v *
    h s(u,v)) = _
  simp [Pi.single_apply]

theorem markedPolarForm_actual (P : I → G) (H : G → ℚ_[p])
    (D : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] G))
    (hd : ∀ x y, D ((1 : ℚ_[p]) ⊗ₜ[ℤ] x) ((1 : ℚ_[p]) ⊗ₜ[ℤ] y) = heightPolar H x y)
    (i j : I) :
    markedPolarForm (markedPolarTable L P H) (Pi.single i 1) (Pi.single j 1) =
      algebraMap ℚ_[p] L (D ((1 : ℚ_[p]) ⊗ₜ[ℤ] P i) ((1 : ℚ_[p]) ⊗ₜ[ℤ] P j)) := by
  rw [markedPolarForm_entries, markedPolarTable_mk, hd]

end
end Q484.Height
