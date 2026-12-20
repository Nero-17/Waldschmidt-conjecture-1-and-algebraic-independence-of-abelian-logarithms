import Q484.MixedSlots.ThreeGridBetaChartN6
open Q484.Mixed Q484.FourierCut
namespace Q484.ChartPhysical
open Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
open scoped PeriodPair
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
theorem threeGridBetaValuesN7 {K L M A ι : Type} [Field K] [Field L] [Algebra K L]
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
    (y : A) (hy : good y) (i : ι) :
    let X := fun P => a i P false + algebraMap K M (E i).b₂ / 12
    let Y := fun P => 2*a i P true + algebraMap K M (E i).a₁*a i P false + algebraMap K M (E i).a₃
    (∀ j, values y (i,j) = ![values y (i,0),X (T y i),Y (T y i)] j) ∧
    ∃ (z : Point ((E i).baseChange L) → ℂ)
      (η : (pp i).lattice.toAddSubgroup →+ ℂ) (v : (pp i).lattice.toAddSubgroup),
      (∀ u ∉ (pp i).lattice, ∀ w : (pp i).lattice.toAddSubgroup,
        tracePeriodZeta (pp i) (u+w.val) = tracePeriodZeta (pp i) u + η w) ∧
      (∀ P Q, z P + z Q - z (P+Q) ∈ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → z P ∉ (pp i).lattice) ∧
      (∀ P, N • P = 0 → P ≠ 0 →
        ℘[pp i] (z P) = σ (X P) ∧ ℘'[pp i] (z P) = σ (Y P)) ∧
      v.val = N • z (T y i) ∧
      σ (values y (i,0)) = η v / N - tracePeriodZeta (pp i) (z (T y i)) := by
  intro X Y
  obtain ⟨g,z,η,v,hφ,shift,add,mem,coord,hv,formula⟩ :=
    model σ.toRingHom 1 (fun b => (hσ b).symm) y hy i
  have hxy (P) (hp : N • P = 0) (np : P ≠ 0) :
      ℘[pp i] (z P) = σ (X P) ∧ ℘'[pp i] (z P) = σ (Y P) := by
    have he := threeGridTorsionEval (E i) P (a i P) (ha i P hp) g σ.toRingHom hφ
    exact ⟨(coord P np).1.trans he.1.symm,(coord P np).2.trans he.2.symm⟩
  have seen (j : Fin 3) := read σ 1 (fun _ => rfl) y (i,j)
  have atT := hxy _ (ht y hy i) (nt y hy i)
  have eq (j : Fin 3) := (seen j).trans
    ((congrFun (hc _ ((preserve 1 y).mp hy)) (i,j)).trans (formula j))
  refine ⟨?_,z,η,v,shift,add,mem,hxy,hv,eq 0⟩
  intro j
  fin_cases j
  · rfl
  · exact σ.injective ((eq 1).trans atT.1)
  · exact σ.injective ((eq 2).trans atT.2)

#print axioms threeGridBetaValuesN7
end Q484.ChartPhysical
