import Q484.CrystalFull.DescendThreeLiftN7
import Q484.CrystalFull.DescendThreeReadN7
import Q484.MixedSlots.ThreeGridPlaceBetaN6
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
theorem descendThreeAllN7 {K L M A ι : Type} [Field K] [Field L] [Algebra K L]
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
    (y : A) (hy : good y) (i : ι)

    (sec : ∀ u ∉ (pp i).lattice, ∀ w ∉ (pp i).lattice, ℘[pp i] u ≠ ℘[pp i] w →
      ℘[pp i] (u+w) = ((℘'[pp i] u-℘'[pp i] w)/(2*(℘[pp i] u-℘[pp i] w)))^2 - ℘[pp i] u - ℘[pp i] w)
    [DecidableEq M] [CharZero M]
    (B : Point ((E i).baseChange M) → M)
    (law : JetModelSlopeLaw ((E i).baseChange M) ((E i).baseChange M)
      (AddEquiv.refl (killedBy N (Point ((E i).baseChange M)))) B)
    (betti : CurveBetti (E i) L) :
    ∃ Q : Point ((E i).baseChange M), N • Q = 0 ∧ Q ≠ 0 ∧
      Point.map (W':=E i) (IsScalarTower.toAlgHom K M L) Q = T y i ∧
      ∀ j : Fin 3, values y (i,j) = ![B Q,
        affineCoords ((E i).baseChange M) Q false + ((E i).baseChange M).b₂/12,
        2*affineCoords ((E i).baseChange M) Q true +
          ((E i).baseChange M).a₁*affineCoords ((E i).baseChange M) Q false +
          ((E i).baseChange M).a₃] j := by
  obtain ⟨Q,hQ,lift⟩ := descendThreeLiftN7 (E i) betti (a i) (ha i) _ (ht y hy i)
  obtain ⟨basis,_⟩ := descendThreeBettiN7 (E i) betti (a i) (ha i)
  have mc : Nat.card {P : Point ((E i).baseChange M) // N • P = 0} = N^2 := by
    change Nat.card (killedBy N (Point ((E i).baseChange M))) = _
    rw [Nat.card_congr basis.toEquiv,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
  have h := descendThreeReadN7 E a ha good T ht nt t U regular preserve coords pp model σ hσ
    values c hc read y hy i sec B law Q lift mc
  obtain ⟨eq,_⟩ := threeGridBetaValuesN7 E a ha good T ht nt t U regular preserve coords pp
    model σ hσ values c hc read y hy i
  have raw (b : Bool) : a i (T y i) b = affineCoords ((E i).baseChange M) Q b := by
    apply (algebraMap M L).injective
    rw [ha i _ (ht y hy i),← lift]
    cases Q with
    | zero => change 0 = algebraMap M L 0; rw [map_zero]
    | some x y hh => cases b <;> rfl
  refine ⟨Q,hQ,?_,lift,?_⟩
  · intro e
    apply nt y hy i
    rw [← lift,e,map_zero]
  · intro j
    have hj := eq j
    simp only [raw,← WeierstrassCurve.map_b₂,h] at hj
    exact hj
#print axioms descendThreeAllN7
end Q484.ChartPhysical
