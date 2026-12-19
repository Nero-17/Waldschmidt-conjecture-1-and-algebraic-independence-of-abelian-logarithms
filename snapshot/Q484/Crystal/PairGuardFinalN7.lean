import Q484.Crystal.PairRealPrimeN6

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Height

theorem PairClassicalN6.ellipticN7 {S : Type} [Fintype S] [DecidableEq S]
    {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois L Ω] [Algebra L ℂ] [IsScalarTower L Ω ℂ]
    {u : Frame ℂ} {v : S → Frame ℂ} {W : Option S → WeierstrassCurve.Affine L}
    {z : ∀ i, CurveBetti (W i) Ω}
    (src : PairClassicalN6 u v W z) : ∀ i, (W i).IsElliptic := by
  refine src (fun curves _ => ∀ i, (curves i).IsElliptic) ?_
  intro M g₂ g₃ ell deg family R betti hper E hzeta hΛ hη hX hbase hS hXC hY
    uD b ha hexp hcD hb compat
  exact ell

#print axioms PairClassicalN6.ellipticN7
end Q484.JointCrystal
