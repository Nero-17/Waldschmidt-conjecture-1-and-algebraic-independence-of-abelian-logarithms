import Q484.MixedSlots.ThreeGridPlaceRowN7
import Q484.MixedSlots.ThreeShiftBettiPlaceN7
import Q484.MixedSlots.ThreeGridBetaValuesN7
import Q484.MixedSlots.ThreeGridPlaceTowerXYN7
open Q484.Height Q484.CrystalFull
open Q484.Mixed Q484.FourierCut
namespace Q484.ChartPhysical
open Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
open scoped PeriodPair
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
theorem threeGridBettiRowN7 {K L M A ι : Type} [Field K] [Field L] [Algebra K L]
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
        ![B (r (T y i)), affineCoords W (Point.map (W' := E i) j (T y i)) false + W.b₂/12,
          2*affineCoords W (Point.map (W' := E i) j (T y i)) true +
          W.a₁*affineCoords W (Point.map (W' := E i) j (T y i)) false + W.a₃] := by
  intro W
  obtain ⟨r,back,row⟩ := threeGridPlaceRowN7 E a ha good T ht nt t U regular preserve coords pp model
    σ hσ values c hc read y hy i card sec j compat D e B law
  have same (b : Bool) : affineCoords W (jetLabelPoint e (r (T y i))) b =
      affineCoords W (Point.map (W' := E i) j (T y i)) b := by
    rw [← back _ (ht y hy i), ← compat, ha i _ (ht y hy i)]
    generalize T y i = P
    cases P with
    | zero => change j 0 = 0; rw [map_zero]
    | some x y h => cases b <;> rfl
  refine ⟨r,back,?_⟩
  rw [← same false, ← same true]
  exact row
#print axioms threeGridBettiRowN7
end Q484.ChartPhysical

namespace Q484.MixedSlots
open Q484.JointCrystal WeierstrassCurve.Affine
theorem threeShiftBettiPlaceRowN7 {K Ω V W L A : Type} [Field K] [Field Ω]
    [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {C : L → WeierstrassCurve.Affine K} (b : ∀ l, CurveBetti (C l) Ω)
    {M : V ⊕ W → Type} [∀ v, Field (M v)] [∀ v, Algebra K (M v)]
    [∀ v, DecidableEq (M v)] (j : ∀ v, Ω →ₐ[K] M v)
    {N d : ℕ} [NeZero N] (t : Multiplicative (Fin d → ZMod N) ≃ A)
    (slot : L → Fin 2 ↪ Fin d) (v : V ⊕ W) (y : A) (i : L) :
    Point.map (W' := C i) (j v)
      (((b i).basis N (NeZero.ne N)).symm
        ((t.symm y).toAdd (slot i 0),(t.symm y).toAdd (slot i 1))).val =
      threeShiftBettiPlaceN7 b j N v i (fun a => (t.symm y).toAdd (slot i a)) := rfl
#print axioms threeShiftBettiPlaceRowN7
end Q484.MixedSlots

