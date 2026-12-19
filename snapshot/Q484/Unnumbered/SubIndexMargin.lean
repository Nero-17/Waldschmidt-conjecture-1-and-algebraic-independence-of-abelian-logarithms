import Q484.Tensor.Lattice
import Q484.Stopping.ColumnBasis
import Q484.Unnumbered.Hadamard

namespace Q484.Tensor
open Module Q484.Stopping

private theorem minorHadamard {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (B : ℝ) (hB : 0 ≤ B) (h : ∀ i j, |(M i j : ℝ)| ≤ B) :
    (M.det.natAbs : ℝ) ≤ (Real.sqrt n)^n * B^n := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let v := fun j => e.repr.symm (WithLp.toLp 2 (fun i => (M i j : ℝ)))
  have hh := Q484.Unnumbered.hadamard e v e.repr.toLinearIsometry
    (fun _ => B) (fun _ => hB) (by
      intro j i
      change |e.repr (v j) i| ≤ B
      simp only [v, LinearIsometryEquiv.apply_symm_apply]
      exact h i j)
  have he : (Matrix.of fun i j => e.repr (v j) i) = (Int.castRingHom ℝ).mapMatrix M := by
    ext i j
    simp only [Matrix.of_apply,v,LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [he, ← RingHom.map_det] at hh
  simpa using hh

theorem subIndexMargin {E G κ : Type*} [AddCommGroup E] [AddCommGroup G]
    [Fintype κ] (hκ : Fintype.card κ = 9) {n : ℕ}
    (b : Basis (Fin n) ℤ E) (T : AddSubgroup E) (t : Basis (Fin n) ℤ T)
    (x : E →ₗ[ℤ] (κ → ℤ))
    (hi : LinearIndependent ℂ (fun i => integralForm ℂ (x (t i))))
    (f : E →+ G) (S : AddSubgroup G) (hs : (S ⊔ f.range).index = 1)
    (B : ℝ) (hB : 0 < B) (h : ∀ i j, |(x (t i) j : ℝ)| ≤ B) :
    (S ⊔ T.map f).index ≤ T.index ∧
    (T.index : ℝ) ≤ (Real.sqrt 9)^n * B^n ∧
    ∀ r : ℝ, r * B^n ≤ ((S ⊔ T.map f).index : ℝ) → r ≤ 3^9 := by
  obtain ⟨e,he⟩ := integralForm_column_basis (fun i => x (t i)) hi
  have hn := Fintype.card_le_of_embedding e
  rw [Fintype.card_fin,hκ] at hn
  let M := Matrix.of fun i j => x (t i) (e j)
  have hm : M.det ≠ 0 := by
    intro hz
    apply he
    change ((Int.castRingHom ℂ).mapMatrix M).det = 0
    rw [← RingHom.map_det,hz,map_zero]
  let g := LinearMap.pi (fun j => (LinearMap.proj (R:=ℤ) (e j)).comp x)
  let A := (Pi.basisFun ℤ (Fin n)).det.compLinearMap g
  have ha : M.det = A b * b.det (fun i => (t i : E)) := by
    have eq := congrArg (fun u => u (fun i => (t i : E))) (A.eq_smul_basis_det b)
    unfold A at eq ⊢
    rw [Pi.basisFun_det] at eq ⊢
    exact eq
  have hd : T.index ∣ M.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det b T t, ha, Int.natAbs_mul]
    exact dvd_mul_left _ _
  have hp := Int.natAbs_pos.mpr hm
  have hl := sublatticeIndexOneBound f T S hs (Nat.pos_of_dvd_of_pos hd hp)
  have hu : (T.index : ℝ) ≤ (Real.sqrt 9)^n * B^n := by
    refine le_trans (b:= (M.det.natAbs : ℝ)) (by exact_mod_cast Nat.le_of_dvd hp hd) ?_
    exact (minorHadamard M B hB.le (fun i j => h i (e j))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (Real.sqrt_le_sqrt (by exact_mod_cast hn)) _) (by positivity))
  refine ⟨hl,hu,fun r hr => ?_⟩
  have h₁ := (hr.trans (by exact_mod_cast hl : ((S ⊔ T.map f).index : ℝ) ≤ T.index)).trans hu
  have h₂ := le_of_mul_le_mul_right h₁ (pow_pos hB n)
  rw [show Real.sqrt 9 = 3 by norm_num] at h₂
  exact h₂.trans (pow_le_pow_right₀ (by norm_num) hn)

#print axioms subIndexMargin

open Filter

theorem subIndexDivergence {α : Type*} {l : Filter α} {r : α → ℝ}
    (hr : Tendsto r l atTop) :
    ∀ᶠ a in l, ∀ (E G κ : Type) [AddCommGroup E] [AddCommGroup G]
      [Fintype κ], Fintype.card κ = 9 → ∀ (n : ℕ)
      (_ : Basis (Fin n) ℤ E) (T : AddSubgroup E) (t : Basis (Fin n) ℤ T)
      (x : E →ₗ[ℤ] (κ → ℤ)),
      LinearIndependent ℂ (fun i => integralForm ℂ (x (t i))) →
      ∀ (f : E →+ G) (S : AddSubgroup G), (S ⊔ f.range).index = 1 →
      ∀ B : ℝ, 0 < B → (∀ i j, |(x (t i) j : ℝ)| ≤ B) →
      ((S ⊔ T.map f).index : ℝ) < r a * B^n := by
  filter_upwards [hr.eventually (eventually_gt_atTop (3^9))] with a ha
  intro E G κ _ _ _ hκ n b T t x hi f S hs B hB h
  exact lt_of_not_ge fun hle =>
    ha.not_ge ((subIndexMargin hκ b T t x hi f S hs B hB h).2.2 _ hle)

#print axioms subIndexDivergence
end Q484.Tensor
