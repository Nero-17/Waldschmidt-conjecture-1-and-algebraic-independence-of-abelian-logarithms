import Q484.HeightFull.RankStopWindowBettiHeight
import Q484.SingleCrystal.ChainRootBettiCoordinates
open CategoryTheory Q484.Readout
namespace Q484.JointCrystal
open Q484.Height.SigmaPeriods Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.Division WeierstrassCurve.Affine NumberField Finset IsDedekindDomain
open Q484.Upper Q484.AddChange Q484.Height.ComplexFactor
open scoped Classical NumberField
set_option maxHeartbeats 900000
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
private theorem groundXY {K D : Type} [Field K] [Field D] [Algebra K D] [DecidableEq D]
    [Algebra K ℂ] [Algebra D ℂ] [IsScalarTower K D ℂ]
    (W : WeierstrassCurve.Affine K) (betti : CurveBetti W D)
    {S X Y : ℂ → ℂ}
    (aff : ∀ z, S z ≠ 0 → ∃ he, betti.exp z = Point.some (X z) (Y z/2) he)
    (zeros : ∀ z, S z = 0 ↔ betti.exp z = 0)
    (a : W.Point) (z : ℂ) (e : betti.exp z = complexPointEmbedding W D (abscissaPoint W (algebraMap K D) a)) (ha : a ≠ 0) :
      algebraMap K ℂ (markedX a) = X z ∧ algebraMap K ℂ (markedY a) = Y z := by
    have hn : abscissaPoint W (algebraMap K D) a ≠ 0 := by
      cases a with
      | zero => exact (ha rfl).elim
      | some => intro h; cases h
    obtain ⟨_,hx,hy⟩ := gridAffineXY W betti.exp aff zeros (abscissaPoint W (algebraMap K D) a) z e hn
    simp only [IsScalarTower.algebraMap_apply K D ℂ]
    cases a with
    | zero => exact (ha rfl).elim
    | some x y h =>
      change algebraMap D ℂ (2 * algebraMap K D y) = Y z at hy
      change _ ∧ algebraMap D ℂ (algebraMap K D (2*y)) = _
      rw [map_mul (algebraMap K D), map_ofNat]
      exact ⟨hx,hy⟩

theorem rankStopWindowBettiCoordinates {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L]
    (M : Bool → WeierstrassCurve K) [∀ i, (M i).IsElliptic]
    (integral : ∀ i, ‖algebraMap K L (M i).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M i).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₆‖ ≤ 1)
    (g₂ g₃ : Bool → K) (eq₂ : ∀ i, g₂ i = (M i).c₄/12) (eq₃ : ∀ i, g₃ i = (M i).c₆/216)
    (M₀ M₁ : ManyNodeVectorModel K) (Rvec : I → M₁.E.points)
    (qBase : ∀ i, WindowLabels i → (markedShort (g₂ true) (g₃ true)).Point) {H : Type} [AddCommGroup H]
    (read : (markedShort (g₂ true) (g₃ true)).Point →+ H) (P : I → H)
    (ind : LinearIndependent ℤ P) (mult : I → ℤ) (hmult : ∀ i, mult i ≠ 0)
    (readEq : ∀ i k, read (qBase i k) = mult i • P k.val) (H₀ : Type) [AddCommGroup H₀] (ground : H₀ →+ (markedShort (g₂ true) (g₃ true)).Point)
    (T₀ : ∀ i, WindowLabels i → Type) [∀ i k, AddCommGroup (T₀ i k)]
    (pr₀ : ∀ i k, T₀ i k →+ H₀) (κ₀ : ∀ i k, (pr₀ i k).ker ≃+ Additive Kˣ)
    (s₀ : ∀ i k, H₀ → T₀ i k) (hs₀ : ∀ i k a, pr₀ i k (s₀ i k a) = a)
    (x₀ : ∀ i k, T₀ i k)
    {S A X Y ζ : ℂ → ℂ} (disc : SlopeDisc S A X Y ζ ⊤)
    {D : Type} [Field D] [Algebra K D] [Algebra.IsAlgebraic K D] [DecidableEq D]
    [Algebra D ℂ] [IsScalarTower K D ℂ]
    (betti : CurveBetti (markedShort (g₂ true) (g₃ true)) D)
    (aff : ∀ z, S z ≠ 0 → ∃ he, betti.exp z = Point.some (X z) (Y z/2) he)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, betti.exp z = 0 ↔ ∃ a, Λ a = z)
    (zeros : ∀ z, S z = 0 ↔ betti.exp z = 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap K ℂ (g₂ true) / 2)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (hpn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (family₀ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))
    (family₁ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    (qm : ∀ i, WindowLabels i → M₁.A.points)
    (b₁ : M₁.A.pointsOver D ≃+ Point ((markedShort (g₂ true) (g₃ true)).baseChange D))
    (hb₁ : letI := weierstrassAction (markedShort (g₂ true) (g₃ true)) D
           ∀ (g : D ≃ₐ[K] D) y, b₁ (g • y) = g • b₁ y)
    (hqD : ∀ i l, b₁ (restrictPoints M₁.A.variety (fieldPointArrow K D) (qm i l)) =
      abscissaPoint (markedShort (g₂ true) (g₃ true)) (algebraMap K D) (qBase i l)) :
    ∃ Csample : ℝ, 0 ≤ Csample ∧
    ∀ {F Z : Type} [Field F] [NumberField F] [Algebra K F] [FiniteDimensional K F] [Algebra F ℂ] [IsScalarTower K F ℂ] [AddCommGroup Z] [Algebra F D] [IsScalarTower K F D] [IsGalois F D] [IsScalarTower F D ℂ],
    let A₀ := M₀.A.pointsOver F
    let A₁ := M₁.A.pointsOver F
    ∀ [DistribMulAction (F ≃ₐ[K] F) Z] [DistribMulAction (F ≃ₐ[K] F) A₀]
    [DistribMulAction (F ≃ₐ[K] F) A₁]
    {N : ℕ} [NeZero N] (x : ℝ)
    (idx : Fin d ≃ Col I (PairIndex I))
    (cop : ¬p ∣ N)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (P₀ : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (base : I → Z →+ A₁)
    (proj : ∀ z : killedBy N Z, ∀ i, base i z.val = (β₁.symm ((basis z).1 i)).val)
    [∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).IsElliptic]
    (φ₀ : A₀ →+ Point ((markedShort (g₂ false) (g₃ false)).baseChange F))
    (φ₁ : A₁ →+ Point ((markedShort (g₂ true) (g₃ true)).baseChange F))
    (inj₀ : Function.Injective φ₀) (inj₁ : Function.Injective φ₁)
    (mark : ∀ i, WindowLabels i → A₁)
    (cast₁ : ∀ y, Point.map (W' := markedShort (g₂ true) (g₃ true)) (IsScalarTower.toAlgHom K F D) (φ₁ y) =
      b₁ (towerPoints K F D M₁.A.variety y))
    (pv : Z →+ (I → M₁.E.ambientPoints F))
    (hRvec : ∀ i, pv P₀ i = restrictPoints M₁.E.total (fieldPointArrow K F) (Rvec i))
    (hbase : ∀ z i, base i z = M₁.E.project _ (pv z i))
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])
    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])
    {T : ∀ i, WindowLabels i → Type} [∀ i j, AddCommGroup (T i j)]
    (pr : ∀ i j, T i j →+ A₁) (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ)
    (sec : ∀ i j, A₁ → T i j) (hsec : ∀ i j a, pr i j (sec i j a) = a)
    (lift : ∀ i j, Z →+ T i j),
    let inc := algebraMap K F
    let j := abscissaPoint (markedShort (g₂ true) (g₃ true)) inc
    let W := ((markedShort (g₂ true) (g₃ true)).baseChange F).toAffine
    let cast := bettiPointCast (bettiComplexEq (markedShort (g₂ true) (g₃ true)) F D)
    let u := cast.toAddMonoidHom.comp betti.exp
    let log' := fun a => Function.invFun u (complexPointEmbedding (markedShort (g₂ true) (g₃ true)) F a)
    (∀ i k z, pr i k (lift i k z) = base i z) →
      (∀ i k a b, algebraMap F ℂ ((κ i k ⟨sec i k a + sec i k b - sec i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hsec,hsec,hsec,sub_self]⟩).toMul : F) =
        sigmaMultiply S (log' (φ₁ a)) (log' (φ₁ b)) (log' (φ₁ (mark i k)))) →
      ∀ (e : H₀ →+ A₁) (tr : ∀ i k, T₀ i k →+ T i k),
      (∀ a, φ₁ (e a) = j (ground a)) →
      (∀ i k, tr i k (x₀ i k) = lift i k P₀) →
      (∀ i k a, e (pr₀ i k a) = pr i k (tr i k a)) →
      (∀ i k u, tr i k ((κ₀ i k).symm (Additive.ofMul u)).val =
        ((κ i k).symm (Additive.ofMul (Units.map inc.toMonoidHom u))).val) →
      (∀ i k, tr i k (s₀ i k (pr₀ i k (x₀ i k))) = sec i k (e (pr₀ i k (x₀ i k)))) →
    ∀     (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) (βbase : I → Fin 2 → ℂ) (gammaMark : PairIndex I → ℂ)
    (charts : Idx → EllipticChart (Labels WindowLabels)) (periods : Idx → FW.Periods)
    (imag : K) (g : Idx → K) (Y : ∀ i, Labels WindowLabels i → K)
    {q : ℕ} 
    {pole : ℕ} (hpole : Fintype.card Blk*pole*q ≤ N^2)
    (hq : Fintype.card Blk*(1+15*(∑ i, Fintype.card (WindowLabels i))+15*(∑ i, Fintype.card (WindowLabels i)))*q ≤ N^2)
    ,
    1 ≤ pole →
    (∀ i : I, Fintype.card (Option (Bool × upperMarks i)) ≤ pole) →
    (∀ i k, mark i k = restrictPoints M₁.A.variety (fieldPointArrow K F) (qm i k)) →
    let τ := IsScalarTower.toAlgHom ℚ F ℂ
    ∀ (Q : Z) (hQ : N • Q = P₀) (c : killedBy N Z ≃+ TorsionCoords I N),
    (∀ a, (c a).1 = (basis a).1) →
    let vec := ManyNodeVectorModel.vector M₀ M₁ β₀ β₁ pv
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A₀) (b : Fin 2 → A₁) =>
      hpMarkedTor pr κ sec hsec (fun i j => lift i j) r z (fun _ => b)
    ChainDoubleInput P₀ Q hQ c β₀ β₁ idx Ω₀ Ω βbase gammaMark charts periods imag g Y
      (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
      (fun z i => base i z) mark φ₀ φ₁ vec tor τ →
    let recv := receivingPlaces F place
    ChainNodeWindowReal idx.symm charts Ω₀ Ω βbase gammaMark periods g Y imag P₀ Q hQ c β₀ β₁
      (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true)) τ q
      (Fintype.card Blk + 15 * ∑ i, Fintype.card (WindowLabels i)) x Csample recv p (fun z i => base i z) mark φ₀ φ₁ vec tor := by
  let W : WeierstrassCurve.Affine K := markedShort (g₂ true) (g₃ true)
  let groundMap := (complexPointEmbedding W D).comp (abscissaPoint W (algebraMap K D))
  have xy := groundXY W betti aff zeros
  obtain ⟨Csample,hs,finish⟩ := rankStopWindowBettiHeight (I:=I) (d:=d) L M integral g₂ g₃ eq₂ eq₃ M₀ M₁ Rvec
    qBase read P ind mult hmult readEq H₀ ground T₀ pr₀ κ₀ s₀ hs₀ x₀ disc groundMap betti.exp h exactness
    (fun a => Function.invFun betti.exp (groundMap a)) (fun a => Function.rightInverse_invFun betti.hexp _)
    zeros (fun a z e ha => (xy a z e ha).1) (fun a z e ha => (xy a z e ha).2) ode
    p hpn family₀ family₁ qm b₁ hb₁ hqD
  refine ⟨Csample,hs,?_⟩
  intro F Z _ _ _ _ _ _ _ _ _ _ _ A₀ A₁ _ _ _ N _ x idx cop place _ _ heq
    P₀ basis β₀ β₁ base proj _ φ₀ φ₁ inj₀ inj₁ mark cast₁
    pv hRvec hbase compat₀ compat₁ T _ pr κ sec hsec lift
  have af (z : ℂ) (hz : S z ≠ 0) : ∃ he,
      bettiPointCast (bettiComplexEq W F D) (betti.exp z) = Point.some (X z) (Y z/2) he := by
    obtain ⟨he,eq⟩ := aff z hz
    rw [eq]
    have he' : ((W.baseChange F).baseChange ℂ).toAffine.Nonsingular (X z) (Y z/2) := by
      rw [← bettiComplexEq W F D]
      exact he
    exact ⟨he',bettiPointCast_some _ rfl rfl he he'⟩
  obtain ⟨comm,law,inj,hx,hy⟩ := chainRootBettiCoordinates (F:=F) W betti (X:=X) (Y:=Y) af zeros
  exact finish x idx cop place heq P₀ basis β₀ β₁ base proj φ₀ φ₁ inj₀ inj₁ mark cast₁
    pv hRvec hbase compat₀ compat₁ pr κ sec hsec lift
      ((bettiPointCast (bettiComplexEq W F D)).symm.toAddMonoidHom.comp (complexPointEmbedding W F))
      (fun a => Function.invFun ((bettiPointCast (bettiComplexEq W F D)).toAddMonoidHom.comp betti.exp)
         (complexPointEmbedding W F a)) comm law inj hx hy
#print axioms rankStopWindowBettiCoordinates
end Q484.JointCrystal
