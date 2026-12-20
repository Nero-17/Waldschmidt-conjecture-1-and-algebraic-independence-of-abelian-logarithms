import Q484.HeightFull.MarkedGroundUnitGood
import Q484.HeightFull.MarkedProjectionData
namespace Q484.Height
open Q484.HeightFull Q484.Geometry CategoryTheory AlgebraicGeometry ComplexFactor
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true

private theorem recoverDivPoint {H : Type*} [AddCommGroup H] {n N : ℕ}
    (cop : n.Coprime N) (x y : H) (hy : N • y = n • x) :
    ∃ z, N • z = x := by
  have hb : (n : ℤ) * n.gcdA N + (N : ℤ) * n.gcdB N = 1 := by
    rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one,Nat.cast_one]
  refine ⟨n.gcdA N • y + n.gcdB N • x, ?_⟩
  rw [smul_add,smul_comm N (n.gcdA N),hy,smul_comm N (n.gcdB N)]
  have eq := congrArg (fun a : ℤ => a • x) hb
  simp only [add_smul,mul_comm (n : ℤ),mul_comm (N : ℤ),mul_smul,natCast_zsmul,one_smul] at eq
  exact eq

variable {I : Type} [LinearOrder I] [Fintype I]
    {L F : Type} [Field L] [Field F] [Algebra L F]
    {G B : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    {H : Type*} [AddCommGroup H]
    (datum : MarkedProjectionData G B F (upperMarks (I:=I)))
    (Rstar : schemePoints G (Over.mk (𝟙 (Spec (.of L)))))
    (φ₀ : schemePoints B (Over.mk (𝟙 (Spec (.of L)))) →+ H)
    (inj₀ : Function.Injective φ₀) {points : I → H}
    (labels : ∀ i j, φ₀ (datum.mark i j) = points j.val)
    (base : ∀ i, letI := datum.isMon i
                 φ₀ (markedGroundMap (datum.baseMap i) Rstar) = points i)
    {n N : ℕ}

include inj₀ labels base in
theorem schemeDivMarkOriginal (Q : schemePoints G (Over.mk (fieldSpecMap L F)))
    (div : N • Q = restrictPoints G (fieldPointArrow L F) Rstar) :
    ∀ i j, ∃ y, N • y = datum.marks i j := by
  intro i j
  letI := datum.isMon j.val
  have he : markedGroundMap (datum.baseMap j.val) Rstar = datum.mark i j :=
    inj₀ ((base j.val).trans (labels i j).symm)
  refine ⟨mapFieldPoints (datum.baseMap j.val) Q, ?_⟩
  rw [← map_nsmul,div,← markedOrbitNatural,he]
  rfl

include inj₀ labels base in
theorem schemeDivMark (cop : n.Coprime N)
    (Q : schemePoints G (Over.mk (fieldSpecMap L F)))
    (div : N • Q = restrictPoints G (fieldPointArrow L F) (n • Rstar)) :
    ∀ i j, ∃ y, N • y = datum.marks i j := by
  rw [map_nsmul] at div
  obtain ⟨Q₀,hQ₀⟩ := recoverDivPoint cop _ Q div
  exact schemeDivMarkOriginal datum Rstar φ₀ inj₀ labels base Q₀ hQ₀

#print axioms schemeDivMarkOriginal
#print axioms schemeDivMark
end Q484.Height
