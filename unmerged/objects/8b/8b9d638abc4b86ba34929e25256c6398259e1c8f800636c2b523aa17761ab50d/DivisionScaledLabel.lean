import Q484.Height.ColumnLinear

namespace Q484.Height
noncomputable section
variable {E Γ I : Type} [AddCommGroup E] [Group Γ] [DistribMulAction Γ E]
  [LinearOrder I] (N : ℕ) (P Q : E) (hQ : N • Q = P)
  (fixed : ∀ g : Γ, g • P = P) (b : killedBy N E ≃+ TorsionCoords I N)

include hQ in
theorem scaled_division_eq (n : ℤ) : N • (n • Q) = n • P := by
  rw [smul_comm N n, hQ]

include fixed in
theorem scaled_fixed (n : ℤ) (g : Γ) : g • (n • P) = n • P := by
  have h := divisionDifference_scale g n (n • P) P rfl
  rw [fixed g,sub_self,smul_zero] at h
  exact sub_eq_zero.mp h

include hQ in
theorem scaled_label_fibre (n a : ℤ) (t : killedBy N E) :
    N • (a • (n • Q) + t.val) = a • (n • P) := by
  rw [smul_add,smul_comm N a,scaled_division_eq N P Q hQ n,
    show N • t.val = 0 from t.property,add_zero]

theorem scaled_cocycle (n : ℤ) (g : Γ) :
    divisionCocycle N (n • P) (n • Q) (scaled_division_eq N P Q hQ n)
      (scaled_fixed P fixed n) g = n • divisionCocycle N P Q hQ fixed g :=
  Subtype.ext (divisionDifference_scale g n (n • Q) Q rfl)

theorem scaled_label_galois (n a : ℤ) (t : killedBy N E) (g : Γ) :
    g • (a • (n • Q) + t.val) =
      a • (n • Q) + (torsionTranslate N g t + a • (n • divisionCocycle N P Q hQ fixed g)).val := by
  apply sub_eq_iff_eq_add'.mp
  rw [divisionRepresentative,add_sub_cancel_left,divisionDifference_scale g n (n • Q) Q rfl]
  rfl

variable [NeZero N]

def scaledColumnLinear (n : ℤ) :=
  columnLinear N (n • P) (n • Q) (scaled_division_eq N P Q hQ n) (scaled_fixed P fixed n) b

theorem scaledColumnLinear_formula (n : ℤ) (g : Γ) (x : MOneCoords I (ZMod N)) :
    scaledColumnLinear N P Q hQ fixed b n g x =
      (x.1, b (torsionTranslate N g (b.symm x.2)) +
        x.1 • (n • b (divisionCocycle N P Q hQ fixed g))) := by
  rw [scaledColumnLinear,columnLinear_apply,column_formula,scaled_cocycle,map_zsmul]

theorem scaledColumnLinear_physical (n a : ℤ) (t : killedBy N E) (g : Γ) :
    g • (a • (n • Q) + t.val) = a • (n • Q) +
      (b.symm (scaledColumnLinear N P Q hQ fixed b n g ((a : ZMod N), b t)).2).val := by
  rw [scaled_label_galois N P Q hQ fixed,scaledColumnLinear_formula]
  simp only [AddEquiv.symm_apply_apply, Int.cast_smul_eq_zsmul, map_add, map_zsmul]

theorem scaledColumnLinear_torsion (n : ℤ) (g : Γ) (v : TorsionCoords I N) :
    scaledColumnLinear N P Q hQ fixed b n g (0,v) =
      columnLinear N P Q hQ fixed b g (0,v) := by
  rw [scaledColumnLinear_formula,columnLinear_apply,column_formula]
  simp

theorem scaledColumnLinear_intertwine (n : ℤ) (g : Γ) (x : MOneCoords I (ZMod N)) :
    let T := fun y : MOneCoords I (ZMod N) => (n • y.1,y.2)
    T (scaledColumnLinear N P Q hQ fixed b n g x) =
      columnLinear N P Q hQ fixed b g (T x) := by
  intro T
  rw [scaledColumnLinear_formula,columnLinear_apply,column_formula]
  dsimp only [T]
  rw [show n • x.1 = (n : ZMod N) * x.1 from zsmul_eq_mul _ _,
    mul_comm (n : ZMod N), mul_smul, Int.cast_smul_eq_zsmul]

theorem scaledColumnLinear_marked_intertwine (n : ℤ) (g : Γ) (x : MOneCoords I (ZMod N)) :
    let T := fun y : MOneCoords I (ZMod N) => (y.1,n • y.2)
    scaledColumnLinear N P Q hQ fixed b n g (T x) =
      T (columnLinear N P Q hQ fixed b g x) := by
  intro T
  rw [scaledColumnLinear_formula,columnLinear_apply,column_formula]
  dsimp only [T]
  have ht (z : killedBy N E) : torsionTranslate N g (n • z) = n • torsionTranslate N g z := by
    apply Subtype.ext
    change g • (n • z.val) = n • (g • z.val)
    have he := divisionDifference_scale g n (n • z.val) z.val rfl
    rw [smul_sub] at he
    exact sub_right_injective he
  rw [map_zsmul,ht,map_zsmul,smul_add,smul_comm n x.1]

#print axioms scaledColumnLinear_physical
#print axioms scaledColumnLinear_marked_intertwine
end
end Q484.Height
