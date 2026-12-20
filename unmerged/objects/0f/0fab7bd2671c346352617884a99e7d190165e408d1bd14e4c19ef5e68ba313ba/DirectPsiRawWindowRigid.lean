import Q484.SignedFull.DirectPsiOrbitDenPure
import Q484.SignedFull.DirectPsiRawWindowVector
import Q484.HeightComplex.RankArchDiskCoord
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.Crystal Q484.CrystalFull
open Q484.Height.SigmaPeriods Q484.JointCrystal Q484.Geometry
open CategoryTheory AlgebraicGeometry Q484.Local Q484.AddSection
open scoped Classical CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

open Q484.AddGraph Q484.AddChange Q484.Projection.ProjectiveChart Q484.Local
set_option synthInstance.maxSize 8192
theorem rawWindowRigid {F K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F]
    [Algebra K F] {N : ℕ} [NeZero N]
    (M : ManyNodeVectorModel K) (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (g₂ g₃ : K) (data : MarkedArchClassical M.E M.e M.s M.c g₂) (E : WeierstrassCurve.Affine F)
    [E.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (h1 : ((markedShort g₂ g₃).baseChange F).a₁ = 0) (h2 : ((markedShort g₂ g₃).baseChange F).a₂ = 0)
    (h3 : ((markedShort g₂ g₃).baseChange F).a₃ = 0) (h4 : ((markedShort g₂ g₃).baseChange F).a₄ = -E.c₄/48)
    (h6 : ((markedShort g₂ g₃).baseChange F).a₆ = -E.c₆/864)
    (φ : M.A.pointsOver F →+ ((markedShort g₂ g₃).baseChange F).Point)
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (deg : M.E.degree = 1) (τ : F →ₐ[K] ℂ)
    (card : Nat.card (killedBy N ((markedShort g₂ g₃).baseChange F).Point) = N^2)
    (b : ((markedShort g₂ g₃).baseChange F).Point → F)
    (law : JetModelSlopeLaw ((markedShort g₂ g₃).baseChange F) E
      (centerRestrict N (gridModelEquiv E ((markedShort g₂ g₃).baseChange F) h1 h2 h3 h4 h6)) b)
    (P : killedBy N (M.A.pointsOver F)) (hp : P ≠ 0) :
    ![M.value (M.pure β P.val),gridAffineX (markedShort g₂ g₃) (φ P.val),gridAffineY (markedShort g₂ g₃) (φ P.val)] =
      psiManyCoord ((markedShort g₂ g₃).baseChange F) E
        (centerRestrict N (gridModelEquiv E ((markedShort g₂ g₃).baseChange F) h1 h2 h3 h4 h6)) b (φ P.val) := by
  have hs := M.pureSlope data g₃ φ inj compat deg τ β
  letI := Fintype.ofEquiv _ β.symm.toEquiv
  haveI : Finite (killedBy N ((markedShort g₂ g₃).baseChange F).Point) :=
    Nat.finite_of_card_ne_zero (by rw [card]; exact pow_ne_zero _ (NeZero.ne N))
  letI := Fintype.ofFinite (killedBy N ((markedShort g₂ g₃).baseChange F).Point)
  have bij : Function.Bijective (torsionProjection N φ) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · intro A B h
      exact Subtype.ext (inj (congrArg Subtype.val h))
    · rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,card,
        Nat.card_congr β.toEquiv,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
  let π := AddEquiv.ofBijective (torsionProjection N φ) bij
  let D := (markedShort g₂ g₃).baseChange F
  let f := centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6)
  let coord := fun Q : killedBy N (M.A.pointsOver F) => if Q = 0 then (0 : Fin 3 → F) else
    ![M.value (M.pure β Q.val),gridAffineX (markedShort g₂ g₃) (φ Q.val),gridAffineY (markedShort g₂ g₃) (φ Q.val)]
  have hxy (Q : killedBy N (M.A.pointsOver F)) (hq : Q ≠ 0) :
      let T := (π Q).val
      let x := affineCoords E (jetLabelPoint f T) false
      let y := affineCoords E (jetLabelPoint f T) true
      coord Q 1 = x + E.b₂/12 ∧ coord Q 2 = 2*y+E.a₁*x+E.a₃ := by
    intro T x y
    have hn : T ≠ 0 := fun h => (map_ne_zero_iff _ π.injective).mpr hq (Subtype.ext h)
    have hv : jetLabelPoint f T = (gridModelEquiv E D h1 h2 h3 h4 h6).symm T :=
      jetLabelPoint_val f T (π Q).property
    simp only [coord,if_neg hq,Matrix.cons_val_one,Matrix.cons_val_two]
    change gridAffineX (markedShort g₂ g₃) T = affineCoords E (jetLabelPoint f T) false + E.b₂/12 ∧
      gridAffineY (markedShort g₂ g₃) T = 2*affineCoords E (jetLabelPoint f T) true +
        E.a₁*affineCoords E (jetLabelPoint f T) false+E.a₃
    rw [hv]
    cases ht : T with
    | zero => exact (hn ht).elim
    | some u v h =>
      change u = (u-E.b₂/12)+E.b₂/12 ∧
        2*v = 2*(v-(E.a₁*(u-E.b₂/12)+E.a₃)/2)+E.a₁*(u-E.b₂/12)+E.a₃
      constructor <;> ring
  have result := chosenTowerCoordRigid D E f π coord card b law (by simp [coord]) hxy
    (by
      intro A B ha hb hab
      simp only [coord,if_neg ha,if_neg hb,if_neg hab]
      exact hs A B ha hb hab) P
  rw [show coord P = _ from if_neg hp] at result
  exact result
#print axioms rawWindowRigid
theorem rawWindowCoordMoving {I : Type} [LinearOrder I] (l : I) {F K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F]
    [Algebra K F] {N : ℕ} [NeZero N]
    (R : ManyNodeVectorModel K) (δ : killedBy N (R.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (W : WeierstrassCurve.Affine K) (χ : R.A.pointsOver F → (W.baseChange F).Point)
    (M : ManyNodeVectorModel K) (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (g₂ g₃ : K) (data : MarkedArchClassical M.E M.e M.s M.c g₂) (E : WeierstrassCurve.Affine F)
    [E.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (h1 : ((markedShort g₂ g₃).baseChange F).a₁ = 0) (h2 : ((markedShort g₂ g₃).baseChange F).a₂ = 0)
    (h3 : ((markedShort g₂ g₃).baseChange F).a₃ = 0) (h4 : ((markedShort g₂ g₃).baseChange F).a₄ = -E.c₄/48)
    (h6 : ((markedShort g₂ g₃).baseChange F).a₆ = -E.c₆/864)
    (φ : M.A.pointsOver F →+ ((markedShort g₂ g₃).baseChange F).Point)
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (deg : M.E.degree = 1) (τ : F →ₐ[K] ℂ)
    (card : Nat.card (killedBy N ((markedShort g₂ g₃).baseChange F).Point) = N^2)
    (b : ((markedShort g₂ g₃).baseChange F).Point → F)
    (law : JetModelSlopeLaw ((markedShort g₂ g₃).baseChange F) E
      (centerRestrict N (gridModelEquiv E ((markedShort g₂ g₃).baseChange F) h1 h2 h3 h4 h6)) b)
    (P : killedBy N (M.A.pointsOver F)) (hp : P ≠ 0) :
    rawWindowCoord (I:=I) R M δ β W (markedShort g₂ g₃) χ φ (.inl l) P.val =
      psiManyCoord ((markedShort g₂ g₃).baseChange F) E
        (centerRestrict N (gridModelEquiv E ((markedShort g₂ g₃).baseChange F) h1 h2 h3 h4 h6)) b (φ P.val) := by
  exact rawWindowRigid M β g₂ g₃ data E h1 h2 h3 h4 h6 φ inj compat deg τ card b law P hp
#print axioms rawWindowCoordMoving
theorem rawWindowCoordRight {I : Type} [LinearOrder I] (l : Fin 2) {F K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F]
    [Algebra K F] {N : ℕ} [NeZero N]
    (R : ManyNodeVectorModel K) (δ : killedBy N (R.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (W : WeierstrassCurve.Affine K) (χ : R.A.pointsOver F → (W.baseChange F).Point)
    (M : ManyNodeVectorModel K) (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (g₂ g₃ : K) (data : MarkedArchClassical M.E M.e M.s M.c g₂) (E : WeierstrassCurve.Affine F)
    [E.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (h1 : ((markedShort g₂ g₃).baseChange F).a₁ = 0) (h2 : ((markedShort g₂ g₃).baseChange F).a₂ = 0)
    (h3 : ((markedShort g₂ g₃).baseChange F).a₃ = 0) (h4 : ((markedShort g₂ g₃).baseChange F).a₄ = -E.c₄/48)
    (h6 : ((markedShort g₂ g₃).baseChange F).a₆ = -E.c₆/864)
    (φ : M.A.pointsOver F →+ ((markedShort g₂ g₃).baseChange F).Point)
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (deg : M.E.degree = 1) (τ : F →ₐ[K] ℂ)
    (card : Nat.card (killedBy N ((markedShort g₂ g₃).baseChange F).Point) = N^2)
    (b : ((markedShort g₂ g₃).baseChange F).Point → F)
    (law : JetModelSlopeLaw ((markedShort g₂ g₃).baseChange F) E
      (centerRestrict N (gridModelEquiv E ((markedShort g₂ g₃).baseChange F) h1 h2 h3 h4 h6)) b)
    (P : killedBy N (M.A.pointsOver F)) (hp : P ≠ 0) :
    rawWindowCoord (I:=I) R M δ β W (markedShort g₂ g₃) χ φ (.inr (.inl l)) P.val =
      psiManyCoord ((markedShort g₂ g₃).baseChange F) E
        (centerRestrict N (gridModelEquiv E ((markedShort g₂ g₃).baseChange F) h1 h2 h3 h4 h6)) b (φ P.val) := by
  exact rawWindowRigid M β g₂ g₃ data E h1 h2 h3 h4 h6 φ inj compat deg τ card b law P hp
#print axioms rawWindowCoordRight
theorem rawWindowCoordLeft {I : Type} [LinearOrder I] (l : Fin 2) {F K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F]
    [Algebra K F] {N : ℕ} [NeZero N]
    (R : ManyNodeVectorModel K) (δ : killedBy N (R.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (W : WeierstrassCurve.Affine K) (χ : R.A.pointsOver F → (W.baseChange F).Point)
    (M : ManyNodeVectorModel K) (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (g₂ g₃ : K) (data : MarkedArchClassical M.E M.e M.s M.c g₂) (E : WeierstrassCurve.Affine F)
    [E.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (h1 : ((markedShort g₂ g₃).baseChange F).a₁ = 0) (h2 : ((markedShort g₂ g₃).baseChange F).a₂ = 0)
    (h3 : ((markedShort g₂ g₃).baseChange F).a₃ = 0) (h4 : ((markedShort g₂ g₃).baseChange F).a₄ = -E.c₄/48)
    (h6 : ((markedShort g₂ g₃).baseChange F).a₆ = -E.c₆/864)
    (φ : M.A.pointsOver F →+ ((markedShort g₂ g₃).baseChange F).Point)
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (deg : M.E.degree = 1) (τ : F →ₐ[K] ℂ)
    (card : Nat.card (killedBy N ((markedShort g₂ g₃).baseChange F).Point) = N^2)
    (b : ((markedShort g₂ g₃).baseChange F).Point → F)
    (law : JetModelSlopeLaw ((markedShort g₂ g₃).baseChange F) E
      (centerRestrict N (gridModelEquiv E ((markedShort g₂ g₃).baseChange F) h1 h2 h3 h4 h6)) b)
    (P : killedBy N (M.A.pointsOver F)) (hp : P ≠ 0) :
    rawWindowCoord (I:=I) M R β δ (markedShort g₂ g₃) W φ χ (.inr (.inr l)) P.val =
      psiManyCoord ((markedShort g₂ g₃).baseChange F) E
        (centerRestrict N (gridModelEquiv E ((markedShort g₂ g₃).baseChange F) h1 h2 h3 h4 h6)) b (φ P.val) := by
  exact rawWindowRigid M β g₂ g₃ data E h1 h2 h3 h4 h6 φ inj compat deg τ card b law P hp
#print axioms rawWindowCoordLeft
end Q484.Signed.Direct
