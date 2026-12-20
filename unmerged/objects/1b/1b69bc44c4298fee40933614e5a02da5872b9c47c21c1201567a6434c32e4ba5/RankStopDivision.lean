import Q484.HeightFull.MarkedUnitOrbitNatural

namespace Q484.Height
open Q484.HeightFull Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

theorem rankStopDivision {H : Type*} [AddCommGroup H] {n₀ N : ℕ}
    (cop : n₀.Coprime N) (R Q : H) (h : N • Q = n₀ • R) :
    ∃ Q', N • Q' = R ∧ n₀ • Q' = Q := by
  have hb : (n₀ : ℤ) * n₀.gcdA N + (N : ℤ) * n₀.gcdB N = 1 := by
    rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one,Nat.cast_one]
  have id (x : H) : n₀.gcdA N • (n₀ • x) + n₀.gcdB N • (N • x) = x := by
    have eq := congrArg (fun a : ℤ => a • x) hb
    simp only [add_smul,mul_comm (n₀ : ℤ),mul_comm (N : ℤ),mul_smul,natCast_zsmul,one_smul] at eq
    exact eq
  refine ⟨n₀.gcdA N • Q + n₀.gcdB N • R, ?_, ?_⟩
  · rw [smul_add,smul_comm N (n₀.gcdA N),h,smul_comm N (n₀.gcdB N),id]
  · rw [smul_add,smul_comm n₀ (n₀.gcdA N),smul_comm n₀ (n₀.gcdB N),← h,id]

variable {L F : Type} [Field L] [Field F] [Algebra L F]
    {G G₀ : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G] [GrpObj G₀] [IsCommMonObj G₀]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of L)))
local notation "U" => Over.mk (fieldSpecMap L F)

theorem rankStopDivisionScheme (r₀ : G ⟶ G₀) [IsMonHom r₀]
    (Rstar : schemePoints G O) {n₀ N : ℕ} (cop : n₀.Coprime N)
    (Q : schemePoints G U)
    (div : N • Q = restrictPoints G (fieldPointArrow L F) (n₀ • Rstar)) :
    ∃ Q' : schemePoints G U,
      N • Q' = restrictPoints G (fieldPointArrow L F) Rstar ∧ n₀ • Q' = Q ∧
      N • mapFieldPoints r₀ Q' = restrictPoints G₀ (fieldPointArrow L F) (markedGroundMap r₀ Rstar) ∧
      n₀ • mapFieldPoints r₀ Q' = mapFieldPoints r₀ Q := by
  rw [map_nsmul] at div
  obtain ⟨Q',hd,hq⟩ := rankStopDivision cop _ Q div
  refine ⟨Q',hd,hq,?_,?_⟩
  · rw [← map_nsmul,hd,markedOrbitNatural]
  · rw [← map_nsmul,hq]

#print axioms rankStopDivision
#print axioms rankStopDivisionScheme
end Q484.Height
