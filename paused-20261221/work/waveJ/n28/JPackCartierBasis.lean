import JPackCartierLine
namespace Q484.CrystalFull
open Matrix

theorem n23_cartier_two_lines {k : Type*} [Field k] [CharP k 2]
    (x y : k) (trace : x+y=1) (degree : x*y=0)
    (B : Matrix (Fin 2) (Fin 2) k) (hB : IsUnit B) :
    ∃ m : ℕ, m ≤ 1 ∧
      let T := B * (diagonal ![x,y] + (m : Matrix (Fin 2) (Fin 2) k)) * B⁻¹
      T *ᵥ (fun i => B i 0) = 0 ∧ T *ᵥ (fun i => B i 1) ≠ 0 := by
  obtain ⟨m,hm,hker⟩ := n23_cartier_line x y trace degree B hB
  refine ⟨m,hm,?_⟩
  intro T
  constructor
  · exact (hker _).mpr ⟨1, (one_smul k _).symm⟩
  · intro h
    obtain ⟨c,hc⟩ := (hker _).mp h
    have he : B *ᵥ ![0,1] = B *ᵥ ![c,0] := by
      funext i
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm] using congrFun hc i
    have hv := Matrix.mulVec_injective_iff_isUnit.mpr hB he
    have hz : (1 : k) = 0 := congrFun hv 1
    exact one_ne_zero hz

end Q484.CrystalFull
