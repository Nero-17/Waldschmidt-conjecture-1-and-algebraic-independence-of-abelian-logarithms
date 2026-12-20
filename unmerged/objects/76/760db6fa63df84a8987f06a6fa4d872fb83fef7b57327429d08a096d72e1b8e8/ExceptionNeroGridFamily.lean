import Q484.Crystal.ExceptionNeroGridCompress

namespace Q484.Crystal

theorem exceptionNeroGridFamily {R H L : Type} [Fintype H] [Field L] [Algebra L ℂ]
    (F : R → H → L) :
    ∃ (n : ℕ) (row : Fin n → R), n ≤ Fintype.card H ∧
      let M : Matrix H (Fin n) L := Matrix.of fun h j => F (row j) h
      let b := M.mulVecLin
      let B := (M.map (algebraMap L ℂ)).mulVecLin
      LinearMap.range B = Submodule.span ℂ (Set.range fun r h => algebraMap L ℂ (F r h)) ∧
      ∀ (κ : (Fin n → L) →ₗ[L] (Fin n → ℂ)),
        (∀ v j, κ v j = algebraMap L ℂ (v j)) →
        ∀ v h, B (κ v) h = algebraMap L ℂ (b v h) := by
  classical
  obtain ⟨n,row,hn,hs⟩ := exceptionNeroGridCompress (K := ℂ) (B := Unit)
    (fun r _ h => algebraMap L ℂ (F r h))
  refine ⟨n,row,hn,?_⟩
  let M : Matrix H (Fin n) L := Matrix.of fun h j => F (row j) h
  constructor
  · rw [Matrix.range_mulVecLin]
    have unit {A : Type} (f : A → H → ℂ) :
        Set.range (fun p : A × Unit => f p.1) = Set.range f := by
      ext y
      constructor
      · rintro ⟨p,rfl⟩
        exact ⟨p.1,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨(i,()),rfl⟩
    rw [unit (fun j => fun h => algebraMap L ℂ (F (row j) h)),
      unit (fun r => fun h => algebraMap L ℂ (F r h))] at hs
    exact hs
  · intro κ hk v h
    change (M.map (algebraMap L ℂ)).mulVec (κ v) h =
      algebraMap L ℂ (M.mulVec v h)
    simp [Matrix.mulVec,dotProduct,hk,map_sum,map_mul]

#print axioms exceptionNeroGridFamily
end Q484.Crystal
