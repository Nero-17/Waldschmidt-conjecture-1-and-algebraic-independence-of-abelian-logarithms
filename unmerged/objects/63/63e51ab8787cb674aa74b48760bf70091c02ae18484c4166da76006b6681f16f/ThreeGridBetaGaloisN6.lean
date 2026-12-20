import Q484.MixedSlots.ThreeGridAllBeta
namespace Q484.ChartPhysical
open Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
open scoped PeriodPair
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
theorem threeGridBetaGaloisN6 {K L M A ι B : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    {N : ℕ} [NeZero N] (E : ι → WeierstrassCurve.Affine K)
    (card : ∀ i, Nat.card {P : Point ((E i).baseChange L) // N • P = 0} = N^2)
    (a : ∀ i, Point ((E i).baseChange L) → Bool → M)
    (ha : ∀ i P, N • P = 0 → ∀ b, algebraMap M L (a i P b) = affineCoords _ P b)
    (good : A → Prop) (T : ∀ y : A, ∀ i, Point ((E i).baseChange L))
    (ht : ∀ y, good y → ∀ i, N • T y i = 0)
    (nt : ∀ y, good y → ∀ i, T y i ≠ 0)
    (act : (M ≃ₐ[K] M) → A → B) (coords : B → ι × Fin 3 → ℂ)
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
      ∀ j, coords (act γ y) (i,j) = ![η v / N - tracePeriodZeta (pp i) (z (T y i)),
        ℘[pp i] (z (T y i)), ℘'[pp i] (z (T y i))] j) :
    ∃ values : A → ι × Fin 3 → M, ∀ (φ : M →+* ℂ) (γ : M ≃ₐ[K] M),
      (∀ c, algebraMap L ℂ (algebraMap M L (γ c)) = φ c) →
      ∀ y, good y → ∀ j, φ (values y j) = coords (act γ y) j := by
  classical
  have aux (y : A) (i : ι) : ∃ w : Fin 3 → M, ∀ (φ : M →+* ℂ) (γ : M ≃ₐ[K] M),
      (∀ c, algebraMap L ℂ (algebraMap M L (γ c)) = φ c) →
      good y → ∀ j, φ (w j) = coords (act γ y) (i,j) := by
    by_cases hy : good y
    · let X := fun P => a i P false + algebraMap K M (E i).b₂ / 12
      let Y := fun P => 2*a i P true + algebraMap K M (E i).a₁*a i P false + algebraMap K M (E i).a₃
      have sep (P) (hp : N • P = 0) (np : P ≠ 0) (ne : P ≠ T y i) (nn : P ≠ -T y i) : X P ≠ X (T y i) := by
        intro he
        have h := congrArg (algebraMap M L) (show a i P false = a i (T y i) false from add_right_cancel he)
        rw [ha i P hp,ha i _ (ht y hy i)] at h
        exact trace_slope_coordinate _ (T y i) P (nt y hy i) np ne nn h.symm
      obtain ⟨b,hb⟩ := threeGridBetaRead (N := N) (card i) (Nat.pos_of_ne_zero (NeZero.ne N))
        X Y (T y i) (ht y hy i) (nt y hy i) sep
      refine ⟨![b,X (T y i),Y (T y i)],?_⟩
      intro φ γ hγ _ j
      obtain ⟨g,z,η,v,hφ,shift,add,mem,coord,hv,hc⟩ := model φ γ hγ y hy i
      have hxy (P) (hp : N • P = 0) (np : P ≠ 0) :
          ℘[pp i] (z P) = φ (X P) ∧ ℘'[pp i] (z P) = φ (Y P) := by
        have he := threeGridTorsionEval (E i) P (a i P) (ha i P hp) g φ hφ
        exact ⟨(coord P np).1.trans he.1.symm,(coord P np).2.trans he.2.symm⟩
      have h := hb φ _ (sec i) z η shift (fun P Q _ _ => add P Q) (fun P _ => mem P) hxy v hv
      have hT := hxy _ (ht y hy i) (nt y hy i)
      rw [hc]
      fin_cases j
      · exact h
      · exact hT.1.symm
      · exact hT.2.symm
    · exact ⟨0,fun _ _ _ h => (hy h).elim⟩
  choose w hw using aux
  refine ⟨fun y j => w y j.1 j.2,?_⟩
  intro φ γ hγ y hy j
  exact hw y j.1 φ γ hγ hy j.2
#print axioms threeGridBetaGaloisN6
end Q484.ChartPhysical
