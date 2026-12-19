import Q484.SignedFull.DirectPsiWindowRealFromPrices
import Q484.SingleCrystal.ChainOptionalOrigin
import Q484.SingleCrystal.ChainNodeReceiveTorus
namespace Q484.JointCrystal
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
theorem chainNodeWindowReceivePrices {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {G : Type} [AddCommGroup G] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    (g₂ g₃ : Bool → K) (u t : ∀ i, WindowLabels i → K)
    (M₀ M₁ : ManyNodeVectorModel K) (Rvec : I → M₁.E.points)
    (E : SigmaExtension (markedShort (g₂ true) (g₃ true)).Point K)
    (qBase : ∀ i, WindowLabels i → (markedShort (g₂ true) (g₃ true)).Point) (origin : Nonempty I → ∃ pt : (markedShort (g₂ true) (g₃ true)).Point, addOrderOf pt = 0)
    (hmarks : ∀ i k, qBase i k ≠ 0) (hord : ∀ i k, markedY (qBase i k) ≠ 0) (H₀ : Type) [AddCommGroup H₀] (ground : H₀ →+ (markedShort (g₂ true) (g₃ true)).Point)
    (T₀ : ∀ i, WindowLabels i → Type) [∀ i k, AddCommGroup (T₀ i k)]
    (pr₀ : ∀ i k, T₀ i k →+ H₀) (κ₀ : ∀ i k, (pr₀ i k).ker ≃+ Additive Kˣ)
    (s₀ : ∀ i k, H₀ → T₀ i k) (hs₀ : ∀ i k a, pr₀ i k (s₀ i k a) = a)
    (x₀ : ∀ i k, T₀ i k)
    {S A X Y ζ : ℂ → ℂ} (disc : SlopeDisc S A X Y ζ ⊤)
    (iotaMap : (markedShort (g₂ true) (g₃ true)).Point →+ G) (quotient : ℂ →+ G)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, quotient z = 0 ↔ ∃ a, Λ a = z)
    (logBase : (markedShort (g₂ true) (g₃ true)).Point → ℂ) (law : ∀ a, quotient (logBase a) = iotaMap a)
    (realize : ∀ a b c, algebraMap K ℂ ((E.μ a b c).toMul : K) =
      sigmaMultiply S (logBase a) (logBase b) (logBase c))
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap K ℂ (g₂ true) / 2)
    (Baway Daway : ℝ) (hBa : 0 ≤ Baway) (hDa : 0 ≤ Daway)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (C C₁ C₀ Crow : ℝ)
    (hc : 0 ≤ C) (ha : 0 ≤ C₁) (hr : 0 ≤ Crow) :
    ∃ M' : ℕ, 0 < M' ∧ ∀ R₀ : ℕ, 0 < R₀ → M' ∣ R₀ →
    ∃ Csample : ℝ, 0 ≤ Csample ∧
    ∀ {F Z : Type} [Field F] [NumberField F] [Algebra K F] [Algebra F ℂ] [AddCommGroup Z],
    let A₀ := M₀.A.pointsOver F
    let A₁ := M₁.A.pointsOver F
    ∀ [DistribMulAction (F ≃ₐ[K] F) Z] [DistribMulAction (F ≃ₐ[K] F) A₀]
    [DistribMulAction (F ≃ₐ[K] F) A₁]
    {N : ℕ} [NeZero N] (x : ℝ)
    (idx : Fin d ≃ Col I (PairIndex I))
    (cop : ¬p ∣ N)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ t a, ‖σ t a‖ = ‖algebraMap F (receiveField F p place t) a‖)
    (P₀ Q : Z) (hQ : N • Q = P₀) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (base : I → Z →+ A₁)
    (proj : ∀ z : killedBy N Z, ∀ i, base i z.val = (β₁.symm ((basis z).1 i)).val)
    (M : Bool → WeierstrassCurve F) [∀ i, (M i).IsElliptic]
    [∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).IsElliptic]
    (h1 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₁ = 0)
    (h2 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₂ = 0)
    (h3 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₃ = 0)
    (h4 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₄ = -(M i).c₄/48)
    (h6 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₆ = -(M i).c₆/864)
    (a1 : ∀ i v, ‖σ v (M i).a₁‖ ≤ 1) (a2 : ∀ i v, ‖σ v (M i).a₂‖ ≤ 1)
    (a3 : ∀ i v, ‖σ v (M i).a₃‖ ≤ 1) (a4 : ∀ i v, ‖σ v (M i).a₄‖ ≤ 1)
    (a6 : ∀ i v, ‖σ v (M i).a₆‖ ≤ 1)
    (φ₀ : A₀ →+ Point ((markedShort (g₂ false) (g₃ false)).baseChange F))
    (φ₁ : A₁ →+ Point ((markedShort (g₂ true) (g₃ true)).baseChange F))
    (inj₀ : Function.Injective φ₀) (inj₁ : Function.Injective φ₁)
    (mark : ∀ i, WindowLabels i → A₁)
    (hn : ∀ i j, (2:ℕ) • φ₁ (mark i j) ≠ 0)
    (hu : ∀ i j, markedX (φ₁ (mark i j)) = algebraMap K F (u i j))
    (ht : ∀ i j, markedY (φ₁ (mark i j)) = algebraMap K F (t i j))
    (hp : (p:ℝ)^12 ≤ Real.exp C)
    (fixed : ∀ i v j, ‖σ v (algebraMap K F (curveCoefficient (K:=fun _ : Unit => Empty)
      (fun _ => g₂ i) (fun _ => g₃ i) (fun _ j => j.elim) (fun _ j => j.elim) j))‖ ≤ Real.exp C)
    (marksBound : ∀ i v j, ‖σ v (algebraMap K F (curveCoefficient (K:=fun _ : Unit => WindowLabels i)
      (fun _ => g₂ true) (fun _ => g₃ true) (fun _ => u i) (fun _ => t i) j))‖ ≤ Real.exp C)

    (pv : Z →+ (I → M₁.E.ambientPoints F))
    (hRvec : ∀ i, pv P₀ i = restrictPoints M₁.E.total (fieldPointArrow K F) (Rvec i))
    (hbase : ∀ z i, base i z = M₁.E.project _ (pv z i))
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])
    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])
    (aux : ∀ i, WindowLabels i → Fin 3 → A₁)
    {T : ∀ i, WindowLabels i → Type} [∀ i j, AddCommGroup (T i j)]
    (pr : ∀ i j, T i j →+ A₁) (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ)
    (sec : ∀ i j, A₁ → T i j) (hsec : ∀ i j a, pr i j (sec i j a) = a)
    (lift : ∀ i j, Z →+ T i j)
,
    let inc := algebraMap K F
    let j := markedMapPoint inc (g₂ true) (g₃ true)
    let W := markedShort (inc (g₂ true)) (inc (g₃ true))
    ∀ (D : SigmaExtension W.Point F) (iotaMap' : W.Point →+ G) (log' : W.Point → ℂ),
      (∀ z, algebraMap F ℂ (inc z) = algebraMap K ℂ z) →
      (∀ a, iotaMap' (j a) = iotaMap a) → (∀ a, quotient (log' a) = iotaMap' a) →
      (∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
        sigmaMultiply S (log' a) (log' b) (log' c)) →
      (∀ a z, quotient z = iotaMap' a → a ≠ 0 → S z ≠ 0) →
      (∀ a z, quotient z = iotaMap' a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z) →
      (∀ a z, quotient z = iotaMap' a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y z) →
    ∀ (φ : A₁ →+ W.Point), Function.Injective φ →
      (∀ a, j a ∈ Set.range φ) → (∀ a, markedX (φ a) = markedX (φ₁ a)) →
      (∀ i k z, pr i k (lift i k z) = base i z) →
      (∀ i k a b, κ i k ⟨sec i k a + sec i k b - sec i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hsec,hsec,hsec,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark i k))) →
      (∀ i k, φ (mark i k) = j (qBase i k)) →
      ∀ (e : H₀ →+ A₁) (tr : ∀ i k, T₀ i k →+ T i k),
      (∀ a, φ (e a) = j (ground a)) →
      (∀ i k, tr i k (x₀ i k) = lift i k P₀) →
      (∀ i k a, e (pr₀ i k a) = pr i k (tr i k a)) →
      (∀ i k u, tr i k ((κ₀ i k).symm (Additive.ofMul u)).val =
        ((κ i k).symm (Additive.ofMul (Units.map inc.toMonoidHom u))).val) →
      (∀ i k, tr i k (s₀ i k (pr₀ i k (x₀ i k))) = sec i k (e (pr₀ i k (x₀ i k)))) →
    ∀     (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) (βbase : I → Fin 2 → ℂ) (gammaMap : PairIndex I → ℂ)
    (charts : Idx → EllipticChart (Labels WindowLabels)) (periods : Idx → FW.Periods)
    (imag : K) (g : Idx → K) (Y : ∀ i, Labels WindowLabels i → K) (τ : F →ₐ[ℚ] ℂ)
    {q : ℕ} 
    {pole : ℕ} (hpole : Fintype.card Blk*pole*q ≤ N^2)
    (hq : Fintype.card Blk*(1+15*(∑ i, Fintype.card (WindowLabels i))+15*(∑ i, Fintype.card (WindowLabels i)))*q ≤ N^2)
    ,
    let vec := ManyNodeVectorModel.vector M₀ M₁ β₀ β₁ pv
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A₀) (b : Fin 2 → A₁) =>
      hpMarkedTor pr κ sec hsec (fun i j => lift i j) r z (fun _ => b)
    ChainDoubleInput P₀ Q hQ basis β₀ β₁ idx Ω₀ Ω βbase gammaMap charts periods imag g Y
      (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
      (fun z i => base i z) mark φ₀ φ₁ vec tor τ →
    ∀ (marked : InfinitePlace F → I → A₁ → Prop)
    (moving : InfinitePlace F → Fin 2 → A₁ → Prop)
    (fixedArch : InfinitePlace F → Fin 2 → A₀ → Prop)
    (hm : ∀ w i (x : A₁) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, marked w i (x + (β₁.symm (e a)).val))
    (hmove : ∀ w j (x : A₁) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, moving w j (x + (β₁.symm (e a)).val))
    (hf : ∀ w j (x : A₀) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, fixedArch w j (x + (β₀.symm (e a)).val))
    (archRaw : ∀ (w : InfinitePlace F) (r : ZMod N) z (a : Fin 2 → A₀) (b : Fin 2 → A₁),
      N • z = r.val • P₀ → (∀ j, N • a j = 0) → (∀ j, N • b j = 0) →
      (∀ i, marked w i ((fun z i => base i z) z i)) → (∀ j, moving w j (b j)) → (∀ j, fixedArch w j (a j)) →
      let ok := manyNodeDoubleGood (fun z i => base i z) mark r z a b
      let u := gridPhysical (J:=Labels (upperMarks (I:=I))) (L:=F) (markedShort (g₂ true) (g₃ true)) r.val N (fun i => φ₁ (combined ((fun z i => base i z) z) (fun _ => b) i))
        (fun i j => φ₁ (marks mark i j)) (manyNodeMarkedVector (vec r z a b)) (tor r z a b)
      let v := gridPhysical (J:=NoLabels) (L:=F) (markedShort (g₂ false) (g₃ false)) r.val N (fun i => φ₀ (a i))
        (fun _ j => Empty.elim j) (fun i => vec r z a b (.inr (false,i))) (fun _ j => Empty.elim j)
      (∀ i, ‖w.embedding (ratio (point ok u) i)‖ ≤ Real.exp (C₁*(1+Real.log N))) ∧
      (∀ i, ‖w.embedding (ratio (point ok v) i)‖ ≤ Real.exp (C₀*(1+Real.log N)))),
    let recv := receivingPlaces F place
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoubleGood (fun z i => base i z) mark)
    let a := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
        (fun z i => base i z) mark φ₀ φ₁ vec tor)
    (∀ y, jointEnvelope (fun w => ∃ i, ratio (point (ok y) (a y)) i = w) (Crow*(1+Real.log N))) →
    ∀ (b δ : FinitePlace F → ℝ) , (∀ v, 0 ≤ b v) → (∀ v, 0 ≤ δ v) →
    (∀ s, coefficientCost s b (fun _ => 0) ≤ Baway*(1+log (R₀*N:ℕ))) → (∀ s, coefficientCost s δ (fun _ => 0) ≤ Daway) →
    let R := fun v : FinitePlace F => exp (2*log ((v ((R₀*N:ℕ):F))⁻¹))
    let X := fun a => markedX (φ₁ a)
    let X₀ := fun a => markedX (φ₀ a)
    let torAway := hpMarkedTor pr κ sec hsec (fun i k => lift i k)
    (∀ v ∉ recv, ∀ y : Fin d → ZMod N,
      let r := y (idx.symm .scalar)
      let dec := curveModelDecode N P₀ Q hQ basis β₀ β₁ (y ∘ idx.symm)
      let z := curveModelMarked N P₀ dec.1
      let a := fun j => (dec.2.1 j).val
      let t := fun j => (dec.2.2 j).val
      N • z = r.val • P₀ → (∀ j, N • a j = 0) → (∀ j, N • t j = 0) →
      (∀ i, (fun z i => base i z) z i ≠ 0 ∧ v (X ((fun z i => base i z) z i)) ≤ R v) →
      (∀ i j, ∀ w ∈ slopeWindow (mark i j) (aux i j), (fun z i => base i z) z i + w ≠ 0 ∧ v (X ((fun z i => base i z) z i + w)) ≤ R v) →
      (∀ j, t j ≠ 0 ∧ v (X (t j)) ≤ R v) → (∀ j, a j ≠ 0 ∧ v (X₀ (a j)) ≤ R v) →


      ∀ i, v (vec r z a t i) ≤ exp (b v)) →
    (∀ v ∉ recv, ∀ y : Fin d → ZMod N,
      let z := hpOrbitInput Q basis β₁ idx (Multiplicative.ofAdd y)
      Good ((fun z i => base i z) z.2.1) mark →
      (∀ i k, ∀ x ∈ slopeWindow (mark i k) (aux i k), (fun z i => base i z) z.2.1 i+x ≠ 0 →
        v (X ((fun z i => base i z) z.2.1 i+x)) ≤ R v) →
      ∀ i k, let t := torAway z.1 z.2.1 z.2.2 i k
             log (max 1 (max (v t) (v (t⁻¹)))) ≤ 66*δ v+14*log ((v ((R₀*N:ℕ):F))⁻¹)) →
    ChainNodeWindowReal idx.symm charts Ω₀ Ω βbase gammaMap periods g Y imag P₀ Q hQ basis β₀ β₁
      (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true)) τ q
      (Fintype.card Blk + 15 * ∑ i, Fintype.card (WindowLabels i)) x Csample recv
      p (fun z i => base i z) mark φ₀ φ₁ vec tor := by

  obtain ⟨B,hB,vector⟩ := ManyNodeVectorModel.receive_double M₀ M₁ Rvec p
  obtain ⟨win,rate,_,units⟩ := chainLiftOrbitReceiveOptional E qBase origin hmarks hord H₀ ground
    T₀ pr₀ κ₀ s₀ hs₀ x₀ disc iotaMap quotient h exactness logBase law realize simple ode L
  obtain ⟨H,_,par⟩ := markedParameterReceive L u t
  obtain ⟨M',hm,run⟩ := chainNodeWindowRealFromPrices (I:=I) (d:=d) g₂ g₃ u t Baway Daway hBa hDa
    p C B (H+66*rate+84*Real.log p) C₁ C₀ Crow hc hB ha hr
  refine ⟨M',hm,?_⟩
  intro R₀ hR hdiv
  obtain ⟨Csample,hs,go⟩ := run R₀ hR hdiv
  refine ⟨Csample,hs,?_⟩
  intro F Z _ _ _ _ _ A₀ A₁ _ _ _ N _ x idx cop place _ _ σ norm
    P₀ Q hQ basis β₀ β₁ base proj M _ _ h1 h2 h3 h4 h6 a1 a2 a3 a4 a6 φ₀ φ₁ inj₀ inj₁
    mark hn hu ht hp fixed marksBound pv hRvec hbase compat₀ compat₁ aux T instT pr κ sec hsec lift
    inc j W D iotaMap' log' comp comm law' realize' nz xread yread φ inj cover coord hl hμ he e tr ec tx tp tk ts
    Ω₀ Ω βbase gammaMap charts periods imag g Ydata τ q pole hpole hq vec tor input marked moving fixedArch
    hm' hmove hf archRaw recv ok a row
  letI := instT
  refine go x idx cop place σ norm P₀ Q hQ basis β₀ β₁ base proj M h1 h2 h3 h4 h6 a1 a2 a3 a4 a6
    φ₀ φ₁ inj₀ inj₁ mark hn hu ht hp fixed marksBound vec aux pr κ sec hsec lift Ω₀ Ω βbase gammaMap charts
    periods imag g Ydata τ (D₀:=15*∑ i, Fintype.card (WindowLabels i)) hpole hq input
    marked moving fixedArch hm' hmove hf archRaw ?_ ?_ row
  · have eq : (fun z i => base i z) = (fun z i => M₁.E.project _ (pv z i)) :=
      funext fun z => funext fun i => hbase z i
    have hv := vector cop P₀ Q hQ basis β₀ β₁ idx pv hRvec (markedShort (g₂ false) (g₃ false))
      (markedShort (g₂ true) (g₃ true)) mark φ₀ inj₀ φ₁ inj₁ compat₀ compat₁
      tor place σ norm (manyNodeReceiveBlock I)
    intro bad
    specialize hv bad
    rw [← eq] at hv
    exact hv
  · refine chainNodeReceiveTorus g₂ g₃ p rate H idx cop place σ norm P₀ Q hQ basis β₀ β₁ base proj M
      h1 h2 h3 h4 h6 a1 a2 a3 a4 a6 φ₀ φ₁ inj₀ inj₁ mark vec pr κ sec hsec lift
      j φ cover coord qBase he win (fun v i k => par F (σ v).toRingHom _ i k _ (hu i k) (ht i k)) ?_
    intro v y
    exact units F D iotaMap' log' comp comm law' realize' nz xread yread
      (σ ((receivingIndex F place).symm v)).toRingHom p (by exact_mod_cast (Fact.out : p.Prime).one_le)
      Z A₁ φ inj mark T pr κ sec hsec lift (fun z i => base i z) hl hμ he P₀ Q N d basis β₁ idx.symm
      hQ e tr ec tx tp tk ts y
#print axioms chainNodeWindowReceivePrices
end Q484.JointCrystal
