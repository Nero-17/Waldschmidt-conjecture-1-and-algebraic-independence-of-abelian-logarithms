import Q484.CrystalFull.DescendThreeCommonReadN7
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine
set_option maxHeartbeats 2400000
theorem descendThreeCommonTowerN7
    {K M M' L : Type} [Field K] [Field M] [Field M'] [Field L]
    [Algebra K M] [Algebra K M'] [Algebra K L] [Algebra M L] [Algebra M' L]
    [IsScalarTower K M L] [IsScalarTower K M' L]
    [DecidableEq M] [DecidableEq M'] [DecidableEq L]
    [Algebra L ℂ] [CharZero M] [CharZero M'] [CharZero L]
    [Normal K M] [Normal K M'] [IsGalois M L] [IsGalois M' L]
    {ι : Type} {N d d' : ℕ} [NeZero N] {E : ι → WeierstrassCurve.Affine K}
    (betti : ∀ i, CurveBetti (E i) L)
    (slot : ι → Fin 2 ↪ Fin d)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hU : ∀ (g : L ≃ₐ[K] L) i, (U (g.restrictNormal M)).val.submatrix (slot i) (slot i) =
      (betti i).finiteMatrix N (NeZero.ne N) g)
    (slot' : ι → Fin 2 ↪ Fin d')
    (U' : (M' ≃ₐ[K] M') →* (Matrix (Fin d') (Fin d') (ZMod N))ˣ)
    (hU' : ∀ (g : L ≃ₐ[K] L) i, (U' (g.restrictNormal M')).val.submatrix (slot' i) (slot' i) =
      (betti i).finiteMatrix N (NeZero.ne N) g)
    (i : ι)
    (B : Point ((E i).baseChange M) → M) (C : Point ((E i).baseChange M') → M')
    (lawB : JetModelSlopeLaw ((E i).baseChange M) ((E i).baseChange M)
      (AddEquiv.refl (killedBy N (Point ((E i).baseChange M)))) B)
    (lawC : JetModelSlopeLaw ((E i).baseChange M') ((E i).baseChange M')
      (AddEquiv.refl (killedBy N (Point ((E i).baseChange M')))) C)
    (P : Point ((E i).baseChange L)) (hp : N • P = 0) (np : P ≠ 0) :
    ∃ (T : Point ((E i).baseChange M)) (T' : Point ((E i).baseChange M')),
      Point.map (W':=E i) (IsScalarTower.toAlgHom K M L) T = P ∧
      Point.map (W':=E i) (IsScalarTower.toAlgHom K M' L) T' = P ∧
      algebraMap M L (B T) = algebraMap M' L (C T') ∧
      Prod.map (algebraMap M L) (algebraMap M L) (descendThreeXYN7 ((E i).baseChange M) T) =
      Prod.map (algebraMap M' L) (algebraMap M' L) (descendThreeXYN7 ((E i).baseChange M') T') := by
  obtain ⟨a, ha⟩ := threeGridDescentN6 betti slot U hU
  obtain ⟨a', ha'⟩ := threeGridDescentN6 betti slot' U' hU'
  exact descendThreeCommonReadN7 (E i) (betti i) (a i) (ha i) (a' i) (ha' i)
    B C lawB lawC P hp np
#print axioms descendThreeCommonTowerN7
end Q484.ChartPhysical
