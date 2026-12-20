import Q484.CrystalFull.DescendThreeAllN7
open Q484.Height Q484.CrystalFull
open Q484.Mixed Q484.FourierCut
namespace Q484.ChartPhysical
open Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
open scoped PeriodPair
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
open Q484.JointCrystal
open scoped Classical
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true
theorem descendThreeRowsN7 {K L M A ι : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    {N : ℕ} [NeZero N] (E : ι → WeierstrassCurve.Affine K)
    (a : ∀ i, Point ((E i).baseChange L) → Bool → M)
    (ha : ∀ i P, N • P = 0 → ∀ b, algebraMap M L (a i P b) = affineCoords _ P b)
    (good : A → Prop) (T : ∀ y : A, ∀ i, Point ((E i).baseChange L))
    (ht : ∀ y, good y → ∀ i, N • T y i = 0)
    (nt : ∀ y, good y → ∀ i, T y i ≠ 0)
    {d : ℕ} (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (regular : (Fin d → Fin N) → Prop)
    (preserve : ∀ γ : M ≃ₐ[K] M, ∀ y, good y ↔
      regular (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd))
    (coords : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (pp : ι → PeriodPair)
    (model : ∀ (φ : M →+* ℂ) (γ : M ≃ₐ[K] M),
      (∀ c, algebraMap L ℂ (algebraMap M L (γ c)) = φ c) →
      ∀ y, good y → ∀ i,
      let W := ((E i).baseChange L).baseChange ℂ
      ∃ (g : L ≃ₐ[K] L) (z : Point ((E i).baseChange L) → ℂ)
        (η : (pp i).lattice.toAddSubgroup →+ ℂ) (v : (pp i).lattice.toAddSubgroup),
      (∀ c, algebraMap L ℂ (g (algebraMap M L c)) = φ c) ∧
      (∀ u ∉ (pp i).lattice, ∀ v : (pp i).lattice.toAddSubgroup,
        tracePeriodZeta (pp i) (u+v.val) = tracePeriodZeta (pp i) u + η v) ∧
      (∀ P Q, z P + z Q - z (P+Q) ∈ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → z P ∉ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → ℘[pp i] (z P) = affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.b₂/12 ∧
        ℘'[pp i] (z P) = 2*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) true +
          W.a₁*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.a₃) ∧
      v.val = N • z (T y i) ∧
      ∀ j, coords (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) (i,j) = ![η v / N - tracePeriodZeta (pp i) (z (T y i)),
        ℘[pp i] (z (T y i)), ℘'[pp i] (z (T y i))] j)
    [Algebra K ℂ] (σ : M →ₐ[K] ℂ)
    (hσ : ∀ a, σ a = algebraMap L ℂ (algebraMap M L a))
    (values : A → ι × Fin 3 → M) (c : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (hc : ∀ x, regular x → c x = coords x)
    (read : ∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
        ∀ y i, φ (values y i) = c (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i)
    

    (sec : ∀ i, ∀ u ∉ (pp i).lattice, ∀ w ∉ (pp i).lattice, ℘[pp i] u ≠ ℘[pp i] w →
      ℘[pp i] (u+w) = ((℘'[pp i] u-℘'[pp i] w)/(2*(℘[pp i] u-℘[pp i] w)))^2 - ℘[pp i] u - ℘[pp i] w)
    [DecidableEq M] [CharZero M]
    (B : ∀ i, Point ((E i).baseChange M) → M)
    (law : ∀ i, JetModelSlopeLaw ((E i).baseChange M) ((E i).baseChange M)
      (AddEquiv.refl (killedBy N (Point ((E i).baseChange M)))) (B i))
    (betti : ∀ i, CurveBetti (E i) L) :
    ∃ T' : A → ∀ i, Point ((E i).baseChange M),
      (∀ y i, N • T' y i = 0) ∧
      (∀ y, ¬ good y → ∀ i, T' y i = 0) ∧
      (∀ y, good y → ∀ i, T' y i ≠ 0) ∧
      (∀ y, good y → ∀ i, Point.map (W':=E i) (IsScalarTower.toAlgHom K M L) (T' y i) = T y i) ∧
      ∀ y, good y → ∀ p : ι × Fin 3, values y p =
        if T' y p.1 = 0 then (0:M) else
          let x := affineCoords ((E p.1).baseChange M) (T' y p.1) false
          let v := affineCoords ((E p.1).baseChange M) (T' y p.1) true
          ![B p.1 (T' y p.1),x+((E p.1).baseChange M).b₂/12,
            2*v+((E p.1).baseChange M).a₁*x+((E p.1).baseChange M).a₃] p.2 := by
  choose Q h using fun y (hy : good y) i =>
    descendThreeAllN7 E a ha good T ht nt t U regular preserve coords pp model σ hσ
      values c hc read y hy i (sec i) (B i) (law i) (betti i)
  refine ⟨fun y i => if hy : good y then Q y hy i else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro y i
    by_cases hy : good y
    · simpa only [dif_pos hy] using (h y hy i).1
    · simp only [dif_neg hy, smul_zero]
  · intro y hy i
    exact dif_neg hy
  · intro y hy i
    simpa only [dif_pos hy] using (h y hy i).2.1
  · intro y hy i
    simpa only [dif_pos hy] using (h y hy i).2.2.1
  · intro y hy p
    rcases p with ⟨i,j⟩
    simp only [dif_pos hy, if_neg (h y hy i).2.1]
    exact (h y hy i).2.2.2 j
#print axioms descendThreeRowsN7
end Q484.ChartPhysical
