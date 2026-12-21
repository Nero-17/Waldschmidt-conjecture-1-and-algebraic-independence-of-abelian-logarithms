import JPackN23
namespace Q484.CrystalFull
open Matrix

theorem n23_cartier_line {k : Type*} [Field k] [CharP k 2]
    (x y : k) (trace : x + y = 1) (degree : x * y = 0)
    (B : Matrix (Fin 2) (Fin 2) k) (hB : IsUnit B) :
    ∃ m : ℕ, m ≤ 1 ∧ ∀ v : Fin 2 → k,
      (B * (diagonal ![x,y] + (m : Matrix (Fin 2) (Fin 2) k)) * B⁻¹) *ᵥ v = 0 ↔
      ∃ c : k, v = c • (fun i => B i 0) := by
  obtain ⟨m,hm,hA⟩ := n23_differential_projection x y trace degree
  have hd := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hl := Matrix.nonsing_inv_mul B hd
  have hr := Matrix.mul_nonsing_inv B hd
  have col (c : k) : B *ᵥ ![c,0] = c • (fun i => B i 0) := by
    funext i
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm]
  refine ⟨m,hm,fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,hA]
  constructor
  · intro h
    have hz : ![0,(B⁻¹ *ᵥ v) 1] = (0 : Fin 2 → k) := by
      apply Matrix.mulVec_injective_iff_isUnit.mpr hB
      rw [Matrix.mulVec_zero]
      exact h
    have h1 : (B⁻¹ *ᵥ v) 1 = 0 := congrFun hz 1
    have hv : B⁻¹ *ᵥ v = ![(B⁻¹ *ᵥ v) 0,0] := by
      funext i
      fin_cases i <;> simp [h1]
    refine ⟨(B⁻¹ *ᵥ v) 0,?_⟩
    rw [← col, ← hv, Matrix.mulVec_mulVec, hr, Matrix.one_mulVec]
  · rintro ⟨c,rfl⟩
    rw [← col, Matrix.mulVec_mulVec,hl,Matrix.one_mulVec]
    funext i
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

end Q484.CrystalFull
