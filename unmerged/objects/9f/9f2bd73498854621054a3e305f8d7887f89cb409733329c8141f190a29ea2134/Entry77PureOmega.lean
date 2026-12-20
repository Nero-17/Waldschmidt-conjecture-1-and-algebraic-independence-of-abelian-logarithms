import Q484.SingleCrystal.ChainNodeBettiOmega
open CategoryTheory Q484.Readout
namespace Q484.Katz
open Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.Division WeierstrassCurve.Affine NumberField Finset IsDedekindDomain
open Q484.Upper Q484.AddChange Q484.Height.ComplexFactor
open scoped Classical NumberField
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {d : ℕ}
local notation "WindowLabels" => (upperMarks (I:=I))
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
local notation "Blk" => CurveBoxBlock I
local notation "Idx" => I ⊕ (Bool × Fin 2)


open Q484.Height.MarkedUnit Real
attribute [local instance] modeLabelsFintype


open Q484.HeightGrid Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Projection.ProjectiveChart
open AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000
theorem entry77PureOmega [IsEmpty I] {UΩ : Type} [Field UΩ] {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {G : Type} [AddCommGroup G] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L]
    (M : Bool → WeierstrassCurve K) [∀ i, (M i).IsElliptic]
    (integral : ∀ i, ‖algebraMap K L (M i).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M i).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₆‖ ≤ 1)
    (g₂ g₃ : Bool → K) (eq₂ : ∀ i, g₂ i = (M i).c₄/12) (eq₃ : ∀ i, g₃ i = (M i).c₆/216)
    (M₀ M₁ : ManyNodeVectorModel K)
    (W₀ W₁ : WeierstrassCurve.Affine UΩ)
    (k : K →+* UΩ) (mk : ((markedShort (g₂ true) (g₃ true)).map k).toAffine = W₁) :
    ∃ hΩ : UΩ → ℝ, (∀ x, 0 ≤ hΩ x) ∧
    (∀ (F : Type) [Field F] [NumberField F] (f : F →+* UΩ) (x : F),
      hΩ (f x) = affineHeight (fun _ : Unit => x)) ∧ ∀
    (ht₀ : W₀.Point → ℝ) (ht₁ : W₁.Point → ℝ)
    (par₀ : ∀ x y, ht₀ (x+y) + ht₀ (x-y) = 2*ht₀ x + 2*ht₀ y)
    (par₁ : ∀ x y, ht₁ (x+y) + ht₁ (x-y) = 2*ht₁ x + 2*ht₁ y)
    (h₀ h₁ : ℝ)
    (diff₀ : ∀ P, |hΩ (markedX P) - 2 * ht₀ P| ≤ h₀)
    (diff₁ : ∀ P, |hΩ (markedX P) - 2 * ht₁ P| ≤ h₁)
    {S A X Y ζ : ℂ → ℂ} (disc : SlopeDisc S A X Y ζ ⊤)
    (iotaMap : (markedShort (g₂ true) (g₃ true)).Point →+ G) (quotient : ℂ →+ G)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, quotient z = 0 ↔ ∃ a, Λ a = z)
    (logBase : (markedShort (g₂ true) (g₃ true)).Point → ℂ) (law : ∀ a, quotient (logBase a) = iotaMap a)
    (zeros : ∀ z, S z = 0 ↔ quotient z = 0)
    (hx₀ : ∀ a z, quotient z = iotaMap a → a ≠ 0 → algebraMap K ℂ (markedX a) = X z)
    (hy₀ : ∀ a z, quotient z = iotaMap a → a ≠ 0 → algebraMap K ℂ (markedY a) = Y z)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap K ℂ (g₂ true) / 2)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (hpn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (family₀ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))
    (family₁ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    {D : Type} [Field D] [Algebra K D] [DecidableEq D]
    (b₁ : M₁.A.pointsOver D ≃+ Point ((markedShort (g₂ true) (g₃ true)).baseChange D))
    (hb₁ : letI := weierstrassAction (markedShort (g₂ true) (g₃ true)) D
           ∀ (g : D ≃ₐ[K] D) y, b₁ (g • y) = g • b₁ y),
    ∃ Csample : ℝ, 0 ≤ Csample ∧
    ∀ {F Z : Type} [Field F] [NumberField F] [Algebra K F] [FiniteDimensional K F] [Algebra F ℂ] [IsScalarTower K F ℂ] [AddCommGroup Z] [Algebra F D] [IsScalarTower K F D] [IsGalois F D],
    let A₀ := M₀.A.pointsOver F
    let A₁ := M₁.A.pointsOver F
    ∀ [DistribMulAction (F ≃ₐ[K] F) Z] [DistribMulAction (F ≃ₐ[K] F) A₀]
    [DistribMulAction (F ≃ₐ[K] F) A₁]
    {N : ℕ} [NeZero N] (x : ℝ)
    (idx : Fin d ≃ Col I (PairIndex I))
    (cop : ¬p ∣ N)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (P₀ Q : Z) (hQ : N • Q = P₀) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    [∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).IsElliptic]
    (φ₀ : A₀ →+ Point ((markedShort (g₂ false) (g₃ false)).baseChange F))
    (φ₁ : A₁ →+ Point ((markedShort (g₂ true) (g₃ true)).baseChange F))
    (inj₀ : Function.Injective φ₀) (inj₁ : Function.Injective φ₁)
    (cast₁ : ∀ y, Point.map (W' := markedShort (g₂ true) (g₃ true)) (IsScalarTower.toAlgHom K F D) (φ₁ y) =
      b₁ (towerPoints K F D M₁.A.variety y))
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])
    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])
    (f : F →+* UΩ) (model₀ : (((markedShort (g₂ false) (g₃ false)).baseChange F).map f).toAffine = W₀)
    (model₁ : (((markedShort (g₂ true) (g₃ true)).baseChange F).map f).toAffine = W₁)
    (tower : ∀ z, f (algebraMap K F z) = k z),
    let inc := algebraMap K F
    let j := abscissaPoint (markedShort (g₂ true) (g₃ true)) inc
    let W := ((markedShort (g₂ true) (g₃ true)).baseChange F).toAffine
    ∀ (iotaMap' : W.Point →+ G) (log' : W.Point → ℂ),
      (∀ a, iotaMap' (j a) = iotaMap a) → (∀ a, quotient (log' a) = iotaMap' a) →
      Function.Injective iotaMap' →
      (∀ a z, quotient z = iotaMap' a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z) →
      (∀ a z, quotient z = iotaMap' a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y z) →
    ∀     (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (charts : Idx → EllipticChart (Labels WindowLabels)) (periods : Idx → FW.Periods)
    (imag : K) (g : Idx → K) (Y : ∀ i, Labels WindowLabels i → K) (τ : F →ₐ[ℚ] ℂ)
    {q : ℕ} 
    (hq : Fintype.card Blk*q ≤ N^2),
    let pv : Z →+ (I → M₁.E.ambientPoints F) := 0
    let pr : ∀ i, WindowLabels i → ℤ →+ A₁ := 0
    let κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ := fun i => isEmptyElim i
    let sec : ∀ i, WindowLabels i → A₁ → ℤ := 0
    let hsec : ∀ i j a, pr i j (sec i j a) = a := fun i => isEmptyElim i
    let lift : ∀ i, WindowLabels i → Z →+ ℤ := 0
    let vec := ManyNodeVectorModel.vector M₀ M₁ β₀ β₁ pv
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A₀) (b : Fin 2 → A₁) =>
      hpMarkedTor pr κ sec hsec (fun i j => lift i j) r z (fun _ => b)
    ChainDoubleInput P₀ Q hQ basis β₀ β₁ idx Ω₀ Ω 0 0 charts periods imag g Y
      (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
      (fun _ _ => 0) 0 φ₀ φ₁ vec tor τ →
    let recv := receivingPlaces F place
    ChainNodeReal idx.symm charts Ω₀ Ω 0 0 periods g Y imag P₀ Q hQ basis β₀ β₁
      (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true)) τ q
      (Fintype.card Blk) x Csample recv := by
  obtain ⟨hΩ,hhΩ,norm,price⟩ := chainNodeBettiOmega (I:=I) (d:=d) (G:=G) L M integral
    g₂ g₃ eq₂ eq₃ M₀ M₁ 0 W₀ W₁ k mk
  refine ⟨hΩ,hhΩ,norm,?_⟩
  intro ht₀ ht₁ par₀ par₁ h₀ h₁ diff₀ diff₁ S A X Y ζ disc iotaMap quotient Λ quasi h
    exactness logBase law zeros hx₀ hy₀ ode p _ _ hpn family₀ family₁ D _ _ _ b₁ hb₁
  obtain ⟨Csample,hs,finish⟩ := price ht₀ ht₁ par₀ par₁ h₀ h₁ diff₀ diff₁
    0 (0 : _ →+ ℤ) 0 linearIndependent_empty_type 0 (fun i => isEmptyElim i)
    (fun i => isEmptyElim i) ℤ 0 (fun _ _ => ℤ) 0 (fun i => isEmptyElim i)
    0 (fun i => isEmptyElim i) 0 disc iotaMap quotient h exactness logBase law zeros hx₀ hy₀ ode
    p hpn family₀ family₁ 0 b₁ hb₁ (fun i => isEmptyElim i)
  refine ⟨Csample,hs,?_⟩
  intro F Z _ _ _ _ _ _ _ _ _ _ A₀ A₁ _ _ _ N _ x idx cop place _ _ heq
    P₀ Q hQ basis β₀ β₁ _ φ₀ φ₁ inj₀ inj₁ cast₁ compat₀ compat₁ f model₀ model₁ tower
    inc j W iotaMap' log' comm law' injι hx hy Ω₀ Ω charts periods imag g Y' τ q hq
    pv pr κ sec hsec lift vec tor input
  have hz : (∑ i, Fintype.card (WindowLabels i)) = 0 := by simp
  have result := finish (F:=F) (Z:=Z) (N:=N) x idx cop place heq P₀ Q hQ basis β₀ β₁
    0 (fun _ i => isEmptyElim i) φ₀ φ₁ inj₀ inj₁ 0 cast₁ pv (fun i => isEmptyElim i)
    (fun _ i => isEmptyElim i) compat₀ compat₁ (T:=fun _ _ => ℤ) pr κ sec hsec lift
    f model₀ model₁ tower iotaMap' log' comm law' injι hx hy (fun i => isEmptyElim i)
    (fun i => isEmptyElim i) 0 0 (by intro a; change φ₁ 0 = abscissaPoint _ _ 0; rw [map_zero]; rfl)
    (fun i => isEmptyElim i) (fun i => isEmptyElim i) (fun i => isEmptyElim i)
    (fun i => isEmptyElim i) Ω₀ Ω 0 0 charts periods imag g Y' τ (q:=q) (pole:=1)
    (by simpa using hq) (by simpa [hz] using hq) input le_rfl
    (fun i => isEmptyElim i) (fun i => isEmptyElim i)
  simpa only [hz,mul_zero,add_zero] using result
#print axioms entry77PureOmega
end Q484.Katz
