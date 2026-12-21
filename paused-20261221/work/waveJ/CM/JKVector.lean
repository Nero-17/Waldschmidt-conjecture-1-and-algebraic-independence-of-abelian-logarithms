import Mathlib

namespace Q484.JointCrystal

/-- A prescribed division point in the quotient has one lift dividing
the prescribed point of the extension by a vector group. -/
theorem unique_vector_division_lift
    (K : Type*) [Field K] [CharZero K]
    {G B : Type*} [AddCommGroup G] [AddCommGroup B]
    (π : G →+ B) (onto : Function.Surjective π) [Module K π.ker]
    (n : ℕ) (hn : 0 < n) (x : G) (q : B) (hq : n • q = π x) :
    ∃! y : G, π y = q ∧ n • y = x := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨z, hz⟩ := onto q
  let error : π.ker := ⟨x - n • z, by
    change π (x - n • z) = 0
    rw [map_sub, map_nsmul, hz, hq, sub_self]⟩
  let correction : π.ker := (n : K)⁻¹ • error
  have hc : n • correction = error := by
    rw [← Nat.cast_smul_eq_nsmul K]
    exact smul_inv_smul₀ hnK error
  have hcG : n • (correction : G) = x - n • z :=
    congrArg (fun w : π.ker => (w : G)) hc
  have hp : π (z + (correction : G)) = q := by
    rw [map_add, hz, show π (correction : G) = 0 from correction.property, add_zero]
  have hd : n • (z + (correction : G)) = x := by
    rw [smul_add, hcG, add_comm, sub_add_cancel]
  refine ⟨z + (correction : G), ⟨hp, hd⟩, ?_⟩
  rintro y ⟨hy, hny⟩
  let difference : π.ker := ⟨y - (z + (correction : G)), by
    change π (y - (z + (correction : G))) = 0
    rw [map_sub, hy, hp, sub_self]⟩
  have hzero : n • difference = 0 := by
    apply Subtype.ext
    change n • (y - (z + (correction : G))) = (0 : G)
    rw [smul_sub, hny, hd, sub_self]
  rw [← Nat.cast_smul_eq_nsmul K] at hzero
  have heq : difference = 0 := by
    calc
      difference = (n : K)⁻¹ • ((n : K) • difference) :=
        (inv_smul_smul₀ hnK difference).symm
      _ = 0 := by rw [hzero, smul_zero]
  exact sub_eq_zero.mp (congrArg (fun w : π.ker => (w : G)) heq)

end Q484.JointCrystal
