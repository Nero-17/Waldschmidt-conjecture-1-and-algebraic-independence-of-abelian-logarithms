import Q484.Crystal.ExceptionNeroFirstPreserve

namespace Q484.Crystal.NeroFirstCopy
open scoped Classical
noncomputable section
variable {I J : Type} {d : ℕ} (e : Coord I J ≃ Fin d)

def threeGridDSlotN7 (l : Label I J) : Fin 2 ↪ Fin d where
  toFun a := e (.inr (l,a))
  inj' := by
    intro a b h
    exact congrArg Prod.snd (Sum.inr.inj (e.injective h))

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem threeGridDColumnN7 (δ : ℂ) (Ω₀ : M₂) (l : Label I J) (b : Fin 2) (x : Fin d) :
    receiveMatrix e δ (fun _ => δ • Ω₀⁻¹) x (threeGridDSlotN7 e l b) =
      ∑ a : Fin 2, if x = threeGridDSlotN7 e l a then δ * (Ω₀⁻¹) a b else 0 := by
  change receiveMatrix e δ (fun _ => δ • Ω₀⁻¹) x (e (.inr (l,b))) =
    ∑ a : Fin 2, if x = e (.inr (l,a)) then δ * (Ω₀⁻¹) a b else 0
  obtain ⟨u,rfl⟩ := e.surjective x
  unfold receiveMatrix
  rw [Matrix.of_apply, e.symm_apply_apply, e.symm_apply_apply]
  rcases u with ⟨⟩ | ⟨m,i⟩
  · simp [e.injective.eq_iff]
  · by_cases h : m = l
    · subst m
      fin_cases i <;> simp [e.injective.eq_iff, Fin.sum_univ_two]
    · simp [e.injective.eq_iff, h]

theorem threeGridDScalarN7 (δ : ℂ) (Ω₀ : M₂) (x : Fin d) :
    receiveMatrix e δ (fun _ => δ • Ω₀⁻¹) x (e (.inl ())) =
      if x = e (.inl ()) then δ else 0 := by
  obtain ⟨u,rfl⟩ := e.surjective x
  unfold receiveMatrix
  rw [Matrix.of_apply, e.symm_apply_apply, e.symm_apply_apply]
  rcases u with ⟨⟩ | ⟨m,i⟩ <;> simp [e.injective.eq_iff]

theorem threeGridDMulVecN7 (δ : ℂ) (Ω₀ : Label I J → M₂) (x : Fin d → ℂ)
    (l : Label I J) (a : Fin 2) :
    (receiveMatrix e δ (fun i => δ • (Ω₀ i)⁻¹)).mulVec x (threeGridDSlotN7 e l a) =
      ((δ • (Ω₀ l)⁻¹).mulVec (fun b => x (threeGridDSlotN7 e l b))) a := by
  let D := receiveMatrix e δ (fun i => δ • (Ω₀ i)⁻¹)
  change (∑ j, D (threeGridDSlotN7 e l a) j * x j) = _
  rw [← Finset.sum_subset (f := fun j => D (threeGridDSlotN7 e l a) j * x j) (Finset.subset_univ
    (Finset.univ.image (threeGridDSlotN7 e l))) (by
      intro j _ hj
      obtain ⟨u,rfl⟩ := e.surjective j
      change receiveMatrix e δ (fun i => δ • (Ω₀ i)⁻¹) (e (.inr (l,a))) (e u) * x (e u) = 0
      unfold receiveMatrix
      rw [Matrix.of_apply, e.symm_apply_apply, e.symm_apply_apply]
      rcases u with ⟨⟩ | ⟨m,i⟩
      · exact zero_mul _
      · have h : l ≠ m := by
          rintro rfl
          exact hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
        simp [h])]
  rw [Finset.sum_image (threeGridDSlotN7 e l).injective.injOn]
  apply Finset.sum_congr rfl
  intro b _
  change receiveMatrix e δ (fun i => δ • (Ω₀ i)⁻¹) (e (.inr (l,a))) (e (.inr (l,b))) *
    x (e (.inr (l,b))) = (δ • (Ω₀ l)⁻¹) a b * x (e (.inr (l,b)))
  unfold receiveMatrix
  rw [Matrix.of_apply, e.symm_apply_apply, e.symm_apply_apply]
  simp

theorem threeGridDMulVecScalarN7 (δ : ℂ) (Ω₀ : Label I J → M₂) (x : Fin d → ℂ) :
    (receiveMatrix e δ (fun i => δ • (Ω₀ i)⁻¹)).mulVec x (e (.inl ())) =
      δ * x (e (.inl ())) := by
  change (∑ j, receiveMatrix e δ (fun i => δ • (Ω₀ i)⁻¹) (e (.inl ())) j * x j) = _
  rw [Finset.sum_eq_single (e (.inl ()))]
  · simp [receiveMatrix]
  · intro j _ hj
    obtain ⟨u,rfl⟩ := e.surjective j
    rcases u with ⟨⟩ | ⟨m,i⟩
    · exact (hj rfl).elim
    · simp [receiveMatrix]
  · simp

#print axioms threeGridDColumnN7
#print axioms threeGridDScalarN7
#print axioms threeGridDMulVecN7
#print axioms threeGridDMulVecScalarN7
end
end Q484.Crystal.NeroFirstCopy



