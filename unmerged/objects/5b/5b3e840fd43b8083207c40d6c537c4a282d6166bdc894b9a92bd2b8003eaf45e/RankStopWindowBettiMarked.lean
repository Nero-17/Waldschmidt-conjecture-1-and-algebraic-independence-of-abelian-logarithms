import Q484.HeightFull.RankStopWindowBettiHeight
import Q484.HeightFull.RankStopWindowBettiCoordinates
import Q484.SingleCrystal.ChainRootBettiMarks
import Q484.SingleCrystal.ChainRootBettiGroundMap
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
theorem rankStopWindowBettiMarked {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L]
    (M : WeierstrassCurve K) [M.IsElliptic]
    (integral : ‖algebraMap K L M.a₁‖ ≤ 1 ∧ ‖algebraMap K L M.a₂‖ ≤ 1 ∧
      ‖algebraMap K L M.a₃‖ ≤ 1 ∧ ‖algebraMap K L M.a₄‖ ≤ 1 ∧ ‖algebraMap K L M.a₆‖ ≤ 1)
    (g₂ g₃ : K) (eq₂ : g₂ = M.c₄/12) (eq₃ : g₃ = M.c₆/216)
    (M₁ : ManyNodeVectorModel K) (Rvec : I → M₁.E.points)
    (marks : I → M₁.A.points) (mult : ℕ)
    (hproject : ∀ i, M₁.E.project _ (Rvec i) = mult • marks i)
    (ind : LinearIndependent ℤ (fun i => M₁.E.project _ (Rvec i)))
    (T₀ : ∀ i, WindowLabels i → Type) [∀ i k, AddCommGroup (T₀ i k)]
    (pr₀ : ∀ i k, T₀ i k →+ M₁.A.points) (κ₀ : ∀ i k, (pr₀ i k).ker ≃+ Additive Kˣ)
    (s₀ : ∀ i k, M₁.A.points → T₀ i k) (hs₀ : ∀ i k a, pr₀ i k (s₀ i k a) = a)
    (x₀ : ∀ i k, T₀ i k)
    {S A X Y ζ : ℂ → ℂ} (disc : SlopeDisc S A X Y ζ ⊤)
    {D : Type} [Field D] [Algebra K D] [IsGalois K D] [DecidableEq D]
    [Algebra D ℂ] [IsScalarTower K D ℂ]
    (betti : CurveBetti (markedShort g₂ g₃) D)
    (aff : ∀ z, S z ≠ 0 → ∃ he, betti.exp z = Point.some (X z) (Y z/2) he)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, betti.exp z = 0 ↔ ∃ a, Λ a = z)
    (zeros : ∀ z, S z = 0 ↔ betti.exp z = 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap K ℂ g₂ / 2)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (hpn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (family₁ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₁.E M₁.e M₁.s M₁.c g₂)
    (b₁ : M₁.A.pointsOver D ≃+ Point ((markedShort g₂ g₃).baseChange D))
    (hb₁ : letI := weierstrassAction (markedShort g₂ g₃) D
           ∀ (g : D ≃ₐ[K] D) y, b₁ (g • y) = g • b₁ y) :
    let qm := fun (i : I) (j : upperMarks i) => marks j.val
    ∃ Csample : ℝ, 0 ≤ Csample ∧
    ∀ {F Z : Type} [Field F] [NumberField F] [Algebra K F] [FiniteDimensional K F] [Algebra F ℂ] [IsScalarTower K F ℂ] [AddCommGroup Z] [Algebra F D] [IsScalarTower K F D] [IsGalois F D] [IsScalarTower F D ℂ],
    let A₁ := M₁.A.pointsOver F
    ∀ [DistribMulAction (F ≃ₐ[K] F) Z] [DistribMulAction (F ≃ₐ[K] F) A₁]
    {N : ℕ} [NeZero N] (x : ℝ)
    (idx : Fin d ≃ Col I (PairIndex I))
    (cop : ¬p ∣ N)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (P₀ : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (base : I → Z →+ A₁)
    (proj : ∀ z : killedBy N Z, ∀ i, base i z.val = (β₁.symm ((basis z).1 i)).val)
    [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (φ₁ : A₁ →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj₁ : Function.Injective φ₁)
    (mark : ∀ i, WindowLabels i → A₁)
    (cast₁ : ∀ y, Point.map (W' := markedShort g₂ g₃) (IsScalarTower.toAlgHom K F D) (φ₁ y) =
      b₁ (towerPoints K F D M₁.A.variety y))
    (pv : Z →+ (I → M₁.E.ambientPoints F))
    (hRvec : ∀ i, pv P₀ i = restrictPoints M₁.E.total (fieldPointArrow K F) (Rvec i))
    (hbase : ∀ z i, base i z = M₁.E.project _ (pv z i))
    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])
    {T : ∀ i, WindowLabels i → Type} [∀ i j, AddCommGroup (T i j)]
    (pr : ∀ i j, T i j →+ A₁) (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ)
    (sec : ∀ i j, A₁ → T i j) (hsec : ∀ i j a, pr i j (sec i j a) = a)
    (lift : ∀ i j, Z →+ T i j),
    let inc := algebraMap K F
    let cast := bettiPointCast (bettiComplexEq (markedShort g₂ g₃) F D)
    let u := cast.toAddMonoidHom.comp betti.exp
    let log' := fun a => Function.invFun u (complexPointEmbedding (markedShort g₂ g₃) F a)
    (∀ i k z, pr i k (lift i k z) = base i z) →
      (∀ i k a b, algebraMap F ℂ ((κ i k ⟨sec i k a + sec i k b - sec i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hsec,hsec,hsec,sub_self]⟩).toMul : F) =
        sigmaMultiply S (log' (φ₁ a)) (log' (φ₁ b)) (log' (φ₁ (mark i k)))) →
      let e := restrictPoints M₁.A.variety (fieldPointArrow K F)
      ∀ (tr : ∀ i k, T₀ i k →+ T i k),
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
    let vec := ManyNodeVectorModel.vector M₁ M₁ β₁ β₁ pv
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A₁) (b : Fin 2 → A₁) =>
      hpMarkedTor pr κ sec hsec (fun i j => lift i j) r z (fun _ => b)
    ChainDoubleInput P₀ Q hQ c β₁ β₁ idx Ω₀ Ω βbase gammaMark charts periods imag g Y
      (markedShort g₂ g₃) (markedShort g₂ g₃)
      (AddMonoidHom.pi base) mark φ₁ φ₁ vec tor τ →
    let recv := receivingPlaces F place
    ChainNodeWindowReal idx.symm charts Ω₀ Ω βbase gammaMark periods g Y imag P₀ Q hQ c β₁ β₁
      (markedShort g₂ g₃) (markedShort g₂ g₃) τ q
      (Fintype.card Blk + 15 * ∑ i, Fintype.card (WindowLabels i)) x Csample recv p (AddMonoidHom.pi base) mark φ₁ φ₁ vec tor := by
  let W : WeierstrassCurve.Affine K := markedShort g₂ g₃
  letI : CharZero D := ⟨fun m n hmn => Nat.cast_injective (R:=K) ((algebraMap K D).injective (by rw [map_natCast,map_natCast]; exact hmn))⟩
  obtain ⟨ground,injGround,eq⟩ := chainRootBettiGround W M₁.A.variety b₁ hb₁
  have lin : LinearIndependent ℤ (fun i => ground (M₁.E.project _ (Rvec i))) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    apply Fintype.linearIndependent_iff.mp ind
    apply injGround
    rw [map_sum,map_zero]
    simpa only [map_zsmul] using ha
  intro qm
  let read : W.Point →+ W.Point := mult • AddMonoidHom.id W.Point
  have readEq (i : I) (k : upperMarks i) :
      read (ground (qm i k)) = (1 : ℤ) • ground (M₁.E.project _ (Rvec k.val)) := by
    rw [one_zsmul,hproject,map_nsmul]
    rfl
  obtain ⟨Csample,hs,finish⟩ := rankStopWindowBettiCoordinates (I:=I) (d:=d) L (fun _ => M) (fun _ => integral) (fun _ => g₂) (fun _ => g₃) (fun _ => eq₂) (fun _ => eq₃) M₁ M₁ Rvec
    (fun i j => ground (qm i j)) read (fun i => ground (M₁.E.project _ (Rvec i)))
    lin (fun _ => 1) (fun _ => one_ne_zero) readEq M₁.A.points ground T₀ pr₀ κ₀ s₀ hs₀ x₀ disc betti aff h exactness zeros ode
    p hpn family₁ family₁ qm b₁ hb₁ (fun i k => eq (qm i k))
  refine ⟨Csample,hs,?_⟩
  intro F Z _ _ _ _ _ _ _ _ _ _ _ A₁ _ _ N _ x idx cop place _ _ heq
    P₀ basis β₁ base proj _ φ₁ inj₁ mark cast₁
    pv hRvec hbase compat₁ T _ pr κ sec hsec lift
  intro inc cast u log' proj' mul e tr
  exact finish x idx cop place heq P₀ basis β₁ β₁ base proj φ₁ φ₁ inj₁ inj₁ mark cast₁
    pv hRvec hbase compat₁ compat₁ pr κ sec hsec lift proj' mul
    e tr (chainRootBettiGroundMap W M₁.A.variety b₁ ground eq φ₁ cast₁)
#print axioms rankStopWindowBettiMarked
end Q484.JointCrystal