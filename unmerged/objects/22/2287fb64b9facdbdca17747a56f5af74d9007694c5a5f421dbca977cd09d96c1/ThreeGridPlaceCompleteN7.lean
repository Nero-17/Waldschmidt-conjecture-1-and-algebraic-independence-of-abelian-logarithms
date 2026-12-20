import Q484.MixedSlots.ThreeGridPlaceRowN7
import Q484.CrystalFull.DescendThreeCompleteN7
import Q484.CrystalFull.DescendThreeInjectionN7
import Q484.CrystalFull.DescendThreeModelN7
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
theorem threeGridPlaceCompleteN7 {K L M A ι : Type} [Field K] [Field L] [Algebra K L]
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
    {F H Z : Type} [NormedField F] [CharZero F] [IsUltrametricDist F] [CompleteSpace F]
    [NormedField H] [CharZero H] [IsUltrametricDist H] [CompleteSpace H] [IsAlgClosed H]
    [Algebra K H] [Algebra M H] [IsScalarTower K M H]
    (j : L →ₐ[K] H) (compat : ∀ x, j (algebraMap M L x) = algebraMap M H x)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
    (H₀ : WeierstrassCurve (traceTransportBall F)) [H₀.IsElliptic]
    (δ : Fin 5 → traceTransportBall F) (φ : F →+* H) (hφ : Isometry φ)
    [Field Z] [Algebra F Z] [IsAlgClosed Z] [Algebra Z ℂ]
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (u : F) (hu : ‖u‖ < 1) (goodN : ¬ p ∣ N)
    (modelEq : (E i).baseChange H =
      (jetModelFive ((traceTransportBall F).subtype ∘ jetModelCoeffs H₀)
        ((traceTransportBall F).subtype ∘ δ)).map
          ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))) :
    let R := traceTransportBall H
    let J₀ := jetModelFive (markedBallMap φ hφ ∘ jetModelCoeffs H₀) (markedBallMap φ hφ ∘ δ)
    let a₁ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₁
    let a₃ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₃
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.b₂
    ∃ (ev : PowerSeries R →+* H) (x y' b : PowerSeries R),
      ev PowerSeries.X = φ u ∧
      (∀ s : PowerSeries R, HasSum (fun n : ℕ => R.subtype (PowerSeries.coeff n s) * (φ u)^n) (ev s)) ∧
      ∀ l : Fin 3, algebraMap M H (values y (i,l)) =
        ev (jetLongNumerator a₁ a₃ b₂ x y' b (![2,0,1] l)) / 12 := by
  intro R J₀ a₁ a₃ b₂
  obtain ⟨h,L₀,_,_,_,atU⟩ := descendThreeCompleteN7 (M:=Z) p H₀ δ φ hφ lattice uniform
  obtain ⟨_,_,_,_,_,_,ev,ex,es,joined⟩ := atU u hu
  obtain ⟨_,_,e,_,B,_,law,marks⟩ := joined N (Nat.pos_of_ne_zero (NeZero.ne N)) goodN
  obtain ⟨eq,z,η,v,shift,add,mem,hxy,hv,readβ⟩ := threeGridBetaValuesN7 E a ha good T ht nt
    t U regular preserve coords pp model σ hσ values c hc read y hy i
  obtain ⟨g,inj,raw⟩ := threeGridPlaceMapN7 (E i) j (algebraMap M L)
    (algebraMap M H) compat N (a i) (ha i)
  obtain ⟨g',inj',rc⟩ := descendThreeInjectionN7 (E i) _ modelEq
    (IsScalarTower.toAlgHom K M H) N (a i) g inj raw
  obtain ⟨r,ra,rk,rn,ri,back⟩ := threeGridPlaceLabelsN7 g' inj' e
  have hT := ht y hy i
  have nT := nt y hy i
  obtain ⟨x,y',b,_,_,_,_,_,_,_,endpt,_⟩ := marks _ (rk _ hT) (rn _ hT nT)
  have hb := threeGridPlaceBetaN6 card (Nat.pos_of_ne_zero (NeZero.ne N))
    (fun P => a i P false + algebraMap K M (E i).b₂ / 12)
    (fun P => 2*a i P true + algebraMap K M (E i).a₁*a i P false + algebraMap K M (E i).a₃)
    (T y i) hT nT (by
      intro P hp np ne nn he
      apply trace_slope_coordinate _ (T y i) P nT np ne nn
      rw [← ha i P hp,← ha i _ hT,show a i P false = a i (T y i) false from add_right_cancel he])
    σ.toRingHom (pp i) sec z η shift (fun P Q _ _ => add P Q) (fun P _ => mem P)
    hxy v hv (values y (i,0)) readβ (algebraMap M H) _ _ e B law r ra rk rn ri (by
      intro P hp _
      rw [back P hp]
      exact (rc P hp).2.2)
  refine ⟨ev,x,y',b,ex,es,?_⟩
  intro l
  have he := congrFun endpt (![2,0,1] l)
  rw [back _ hT] at he
  refine Eq.trans ?_ he.symm
  fin_cases l
  · exact hb
  · rw [eq]
    exact (rc _ hT).2.2.1
  · rw [eq]
    exact (rc _ hT).2.2.2

#print axioms threeGridPlaceCompleteN7
end Q484.ChartPhysical
