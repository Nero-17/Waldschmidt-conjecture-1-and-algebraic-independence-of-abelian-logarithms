import Q484.MixedSlots.ThreeGridPlaceBetaN6
namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull Q484.Height WeierstrassCurve.Affine
theorem descendThreeUniqueN7 {M : Type} [Field M] [DecidableEq M] [CharZero M]
    (D : WeierstrassCurve M) {N : ℕ} [NeZero N]
    (card : Nat.card {P : Point D.toAffine // N • P = 0} = N^2)
    (B C : Point D.toAffine → M)
    (lawB : JetModelSlopeLaw D D
      (AddEquiv.refl (killedBy N (Point D.toAffine))) B)
    (lawC : JetModelSlopeLaw D D
      (AddEquiv.refl (killedBy N (Point D.toAffine))) C)
    (T : Point D.toAffine) (ht : N • T = 0) (nt : T ≠ 0) :
    B T = C T := by
  obtain ⟨R,hr,ho,_⟩ := threeGridBeta card (NeZero.pos N)
    (fun P => affineCoords D.toAffine P false)
    (fun P => affineCoords D.toAffine P true) T ht nt
  have tel := trace_slope_telescope (fun P => B P - C P) R T N
    (fun _ => (0 : M)) ht (by
      intro j _
      obtain ⟨np,ne,nn,_⟩ := trace_slope_orbit_outside ht ho j
      have hp : N • (R + j • T) = 0 := by
        rw [nsmul_add, ← mul_nsmul, Nat.mul_comm j N, mul_nsmul,
          ht, hr, nsmul_zero, add_zero]
      have se := (trace_slope_coordinate D.toAffine T _ nt np ne nn).symm
      obtain ⟨a,b,c,d,f,h₁,h₂,h₃,h₄⟩ := lawB _ _ hp ht np nt se
      obtain ⟨a',b',c',d',f',k₁,k₂,k₃,k₄⟩ := lawC _ _ hp ht np nt se
      rw [add_nsmul,one_nsmul,← add_assoc]
      have eq := h₄.trans k₄.symm
      linear_combination h₃ - h₁ - h₂ - k₃ + k₁ + k₂ - eq)
  simp only [Finset.sum_const_zero] at tel
  exact sub_eq_zero.mp ((mul_eq_zero.mp tel).resolve_left
    (Nat.cast_ne_zero.mpr (NeZero.ne N)))
#print axioms descendThreeUniqueN7
end Q484.ChartPhysical

