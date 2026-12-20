import Q484.MixedSlots.ThreeGridBetaValuesN7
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
theorem descendThreeReadN7 {K L M A ι : Type} [Field K] [Field L] [Algebra K L]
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
    [DecidableEq M] [CharZero M]
    (B : Point ((E i).baseChange M) → M)
    (law : JetModelSlopeLaw ((E i).baseChange M) ((E i).baseChange M)
      (AddEquiv.refl (killedBy N (Point ((E i).baseChange M)))) B)
    (Q : Point ((E i).baseChange M))
    (lift : Point.map (W':=E i) (IsScalarTower.toAlgHom K M L) Q = T y i)
    (mc : Nat.card {P : Point ((E i).baseChange M) // N • P = 0} = N^2) :
    values y (i,0) = B Q := by
  obtain ⟨eq,z,η,v,shift,add,mem,hxy,hv,readβ⟩ := threeGridBetaValuesN7 E a ha good T ht nt
    t U regular preserve coords pp model σ hσ values c hc read y hy i
  let D := (E i).baseChange M
  let g := Point.map (W':=E i) (IsScalarTower.toAlgHom K M L)
  have inj : Function.Injective g := Point.map_injective (W':=E i) _
  have hQ : N • Q = 0 := inj (by rw [map_nsmul,show g Q = T y i from lift,ht y hy i,map_zero])
  have nQ : Q ≠ 0 := fun h => nt y hy i (lift.symm.trans ((congrArg g h).trans (map_zero g)))
  have hg (P : Point D) (hp : N • P = 0) : N • g P = 0 := by rw [← map_nsmul,hp,map_zero]
  have raw (P : Point D) (hp : N • P = 0) (b : Bool) :
      a i (g P) b = affineCoords D P b := by
    apply (algebraMap M L).injective
    rw [ha i _ (hg P hp)]
    cases P with
    | zero => change 0 = algebraMap M L 0; rw [map_zero]
    | some x y h => cases b <;> rfl
  rw [← show g Q = T y i from lift] at readβ
  refine threeGridPlaceBetaN6 mc (NeZero.pos N)
    (fun P => affineCoords D P false + D.b₂ / 12)
    (fun P => 2*affineCoords D P true + D.a₁*affineCoords D P false + D.a₃)
    Q hQ nQ (fun P _ np ne nn he => trace_slope_coordinate _ Q P nQ np ne nn (add_right_cancel he))
    σ.toRingHom (pp i) sec (z ∘ g) η shift ?_ ?_ ?_ v ?_ (values y (i,0)) readβ
    (RingHom.id M) D D (AddEquiv.refl _) B law id (fun _ _ _ _ => rfl)
    (fun _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) ?_
  · intro P R _ _
    simp only [Function.comp_apply,map_add]
    exact add _ _
  · intro P _ np
    exact mem _ (fun h => np (inj (h.trans (map_zero g).symm)))
  · intro P hp np
    have h := hxy (g P) (hg P hp) (fun h => np (inj (h.trans (map_zero g).symm)))
    rw [raw P hp false,raw P hp true,← WeierstrassCurve.map_b₂] at h
    exact h
  · simpa only [Function.comp_apply,show g Q = T y i from lift] using hv
  · intro P hp _
    simp only [id_eq]
    rw [jetLabelPoint_val _ P hp]
    exact ⟨rfl,rfl⟩
#print axioms descendThreeReadN7
end Q484.ChartPhysical


