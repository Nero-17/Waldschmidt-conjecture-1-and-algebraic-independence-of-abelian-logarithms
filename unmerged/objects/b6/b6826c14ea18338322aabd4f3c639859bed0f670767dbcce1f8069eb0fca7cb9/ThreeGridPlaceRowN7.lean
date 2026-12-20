import Q484.MixedSlots.ThreeGridBetaValuesN7
import Q484.MixedSlots.ThreeGridPlaceTowerXYN7
open Q484.Height Q484.CrystalFull
open Q484.Mixed Q484.FourierCut
namespace Q484.ChartPhysical
open Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
open scoped PeriodPair
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
theorem threeGridPlaceRowN7 {K L M A ι : Type} [Field K] [Field L] [Algebra K L]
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
    (card : Nat.card {P : Point ((E i).baseChange L) // N • P = 0} = N^2)
    (sec : ∀ u ∉ (pp i).lattice, ∀ w ∉ (pp i).lattice, ℘[pp i] u ≠ ℘[pp i] w →
      ℘[pp i] (u+w) = ((℘'[pp i] u-℘'[pp i] w)/(2*(℘[pp i] u-℘[pp i] w)))^2 - ℘[pp i] u - ℘[pp i] w)
    {H k : Type} [Field H] [CharZero H] [DecidableEq H] [Field k] [DecidableEq k]
    [Algebra K H] [Algebra M H] [IsScalarTower K M H]
    (j : L →ₐ[K] H) (compat : ∀ x, j (algebraMap M L x) = algebraMap M H x)
    (D : WeierstrassCurve k)
    (e : killedBy N (Point ((E i).baseChange H)) ≃+ killedBy N D.toAffine.Point)
    (B : D.toAffine.Point → H) (law : JetModelSlopeLaw D ((E i).baseChange H) e B) :
    let W := (E i).baseChange H
    ∃ r : Point ((E i).baseChange L) → D.toAffine.Point,
      (∀ P, N • P = 0 → ∀ b, algebraMap M H (a i P b) = affineCoords W (jetLabelPoint e (r P)) b) ∧
      (fun l => algebraMap M H (values y (i,l))) =
        ![B (r (T y i)), affineCoords W (jetLabelPoint e (r (T y i))) false + W.b₂/12,
          2*affineCoords W (jetLabelPoint e (r (T y i))) true +
          W.a₁*affineCoords W (jetLabelPoint e (r (T y i))) false + W.a₃] := by
  intro W
  obtain ⟨eq,z,η,v,shift,add,mem,hxy,hv,readβ⟩ := threeGridBetaValuesN7 E a ha good T ht nt
    t U regular preserve coords pp model σ hσ values c hc read y hy i
  have sep (P) (hp : N • P = 0) (np : P ≠ 0) (ne : P ≠ T y i) (nn : P ≠ -T y i) :
      a i P false ≠ a i (T y i) false := by
    intro h
    apply trace_slope_coordinate _ (T y i) P (nt y hy i) np ne nn
    rw [← ha i P hp,← ha i _ (ht y hy i),h]
  obtain ⟨r,back,hβ,hrow⟩ := threeGridPlaceTowerXYN7 (E i) j compat (a i) (ha i) card
    (Nat.pos_of_ne_zero (NeZero.ne N)) (T y i) (ht y hy i) (nt y hy i) sep σ.toRingHom
    (pp i) sec z η shift (fun P Q _ _ => add P Q) (fun P _ => mem P)
    (by
      intro P hp np
      rw [WeierstrassCurve.map_b₂]
      exact hxy P hp np)
    v hv (values y (i,0)) readβ D e B law
  refine ⟨r,back,?_⟩
  rw [WeierstrassCurve.map_b₂] at hrow
  funext l
  fin_cases l
  · exact hβ
  · rw [eq]
    exact congrFun hrow 0
  · rw [eq]
    exact congrFun hrow 1

#print axioms threeGridPlaceRowN7
end Q484.ChartPhysical
