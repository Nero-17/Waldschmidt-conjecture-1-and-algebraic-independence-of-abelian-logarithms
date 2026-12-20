import Q484.SingleCrystal.WindowBettiPeriod
import Q484.JointCrystal.ManyPairPoints
namespace Q484.JointCrystal
open Q484.Height Q484.CrystalFull WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {S K F L : Type} [Fintype S] [DecidableEq S] [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra F ℂ] [Algebra L ℂ] [IsScalarTower F L ℂ] [DecidableEq F] [DecidableEq L]
    {N d : ℕ} [NeZero N] (h : Fin d ≃ Letter S)
    {W : Option S → WeierstrassCurve.Affine K} (D : ∀ i, CurveBetti (W i) L)

def manyPairLatticeIndex (y : Fin d → ZMod N) (i : Option S × Fin 2) : ℤ × ℤ :=
  (↑(y (h.symm (i.1,0,i.2))).val,↑(y (h.symm (i.1,1,i.2))).val)

theorem manyPairLatticePeriod (P : (Fin d → ZMod N) → ManyNodePoints W F N)
    (hp : ∀ y i j, Point.map (W' := W i) (IsScalarTower.toAlgHom K F L) (P y i j).val =
        (manyNodeDecode D N (y ∘ h.symm) i j).val)
    (y : Fin d → ZMod N) (i : Option S × Fin 2) :
    bettiPointCast (bettiComplexEq (W i.1) F L)
      ((D i.1).exp ((D i.1).Λ (manyPairLatticeIndex h y i) / N)) =
       complexPointEmbedding (W i.1) F (P y i.1 i.2).val := by
  let a := D i.1
  have eq : manyNodeDecode D N (y ∘ h.symm) i.1 i.2 =
      algebraicPeriod (W i.1) L a.exp a.Λ a.hexp a.hinj a.exactness N (NeZero.ne _)
        (a.ha N (NeZero.ne _)) (manyPairLatticeIndex h y i) := by
    apply (a.basis N (NeZero.ne _)).injective
    change a.basis N _ ((a.basis N (NeZero.ne _)).symm
      (y (h.symm (i.1,0,i.2)),y (h.symm (i.1,1,i.2)))) = _
    rw [AddEquiv.apply_symm_apply]
    unfold CurveBetti.basis algebraicBettiBasis
    rw [bettiBasis_apply]
    simp [manyPairLatticeIndex]
  rw [← bettiComplexPoint (L:=L),hp,eq,algebraicPeriod_complex]
  simp [a,Rat.smul_def,div_eq_mul_inv,mul_comm]

#print axioms manyPairLatticePeriod
end
end Q484.JointCrystal

