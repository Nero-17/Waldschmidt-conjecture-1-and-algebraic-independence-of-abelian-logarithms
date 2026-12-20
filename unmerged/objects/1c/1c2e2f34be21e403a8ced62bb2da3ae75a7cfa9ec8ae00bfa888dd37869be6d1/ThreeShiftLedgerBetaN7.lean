import Q484.MixedSlots.ThreeGridBetaChartN6
import Q484.MixedSlots.ThreeGridPadN6
open Q484.Mixed Q484.FourierCut
namespace Q484.MixedSlots
open Q484.Crystal Q484.ChartPhysical WeierstrassCurve.Affine
open scoped PeriodPair
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
theorem threeShiftLedgerBetaN7 {K L M A ι : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    {N : ℕ} [NeZero N] (E : ι → WeierstrassCurve.Affine K)
    (card : ∀ i, Nat.card {P : Point ((E i).baseChange L) // N • P = 0} = N^2)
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
    (sec : ∀ i, ∀ u ∉ (pp i).lattice, ∀ w ∉ (pp i).lattice, ℘[pp i] u ≠ ℘[pp i] w →
      ℘[pp i] (u+w) = ((℘'[pp i] u-℘'[pp i] w)/(2*(℘[pp i] u-℘[pp i] w)))^2 - ℘[pp i] u - ℘[pp i] w)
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
        ℘[pp i] (z (T y i)), ℘'[pp i] (z (T y i))] j) :
    ∀ [Algebra K ℂ] (σ : M →ₐ[K] ℂ),
      (∀ a, σ a = algebraMap L ℂ (algebraMap M L a)) →
    ∃ values : A → ι × Fin 3 → M, ∃ seen : (Fin d → Fin N) → ι × Fin 3 → ℂ,
      (∀ x, regular x → seen x = coords x) ∧
      (∀ φ : M →ₐ[K] ℂ, ∀ γ : M ≃ₐ[K] M, (∀ z, σ (γ z) = φ z) →
        ∀ y i, φ (values y i) = seen (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i) ∧
      (∀ (γ : M ≃ₐ[K] M) y i, γ (values y i) = values (threeGridAction t (U γ) y) i) ∧
      ∀ y, good y → ∀ i,
        ∃ (z : ℂ) (η : (pp i).lattice.toAddSubgroup →+ ℂ)
          (v : (pp i).lattice.toAddSubgroup),
          v.val = N • z ∧ z ∉ (pp i).lattice ∧
          σ (values y (i,0)) = η v / N - tracePeriodZeta (pp i) z ∧
          σ (values y (i,1)) = ℘[pp i] z ∧ σ (values y (i,2)) = ℘'[pp i] z := by
  intro _ σ hσ
  obtain ⟨values,seen,hc,read⟩ := threeGridBetaChartN6
    E card a ha good T ht nt t U regular preserve coords pp sec model σ hσ
  refine ⟨values,seen,hc,read,?_,?_⟩
  · intro γ y i
    have h := read (σ.comp γ.toAlgHom) γ (fun _ => rfl) y i
    have one (x : A) : threeGridAction t (U 1) x = x := by
      rw [map_one]
      change t (Multiplicative.ofAdd ((1 : Matrix (Fin d) (Fin d) (ZMod N)).mulVec
        (t.symm x).toAdd)) = x
      rw [Matrix.one_mulVec]
      exact t.apply_symm_apply x
    have h' := read σ 1 (fun _ => rfl) (threeGridAction t (U γ) y) i
    rw [one] at h'
    exact σ.injective (h.trans h'.symm)
  · intro y hy i
    obtain ⟨g,z,η,v,_,_,_,mem,_,hv,formula⟩ :=
      model σ.toRingHom 1 (fun b => (hσ b).symm) y hy i
    have eq (j : Fin 3) := (read σ 1 (fun _ => rfl) y (i,j)).trans
      ((congrFun (hc _ ((preserve 1 y).mp hy)) (i,j)).trans (formula j))
    exact ⟨z (T y i),η,v,hv,mem _ (nt y hy i),eq 0,eq 1,eq 2⟩

#print axioms threeShiftLedgerBetaN7
end Q484.MixedSlots
