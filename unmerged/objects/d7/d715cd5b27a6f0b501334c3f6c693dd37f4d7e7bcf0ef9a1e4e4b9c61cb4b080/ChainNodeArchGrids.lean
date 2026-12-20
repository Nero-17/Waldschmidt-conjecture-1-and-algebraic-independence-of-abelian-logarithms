import Q484.SingleCrystal.ChainNodePricedModel
import Q484.SingleCrystal.ChainNodeArchGridsMarked
import Q484.SingleCrystal.ChainNodeArchModel
import Q484.SingleCrystal.ChainNodeJointRow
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
theorem chainNodeArchGrids {UΩ : Type} [Field UΩ] {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {G : Type} [AddCommGroup G] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L]
    (M : Bool → WeierstrassCurve K) [∀ i, (M i).IsElliptic]
    (integral : ∀ i, ‖algebraMap K L (M i).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M i).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₆‖ ≤ 1)
    (g₂ g₃ : Bool → K) (eq₂ : ∀ i, g₂ i = (M i).c₄/12) (eq₃ : ∀ i, g₃ i = (M i).c₆/216) (u t : ∀ i, WindowLabels i → K)
    (M₀ M₁ : ManyNodeVectorModel K) (Rvec : I → M₁.E.points)
    (W₀ W₁ : WeierstrassCurve.Affine UΩ)
    (hΩ : UΩ → ℝ) (hhΩ : ∀ x, 0 ≤ hΩ x)
    (norm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* UΩ) (x : F),
      hΩ (f x) = affineHeight (fun _ : Unit => x))
    (ht₀ : W₀.Point → ℝ) (ht₁ : W₁.Point → ℝ)
    (par₀ : ∀ x y, ht₀ (x+y) + ht₀ (x-y) = 2*ht₀ x + 2*ht₀ y)
    (par₁ : ∀ x y, ht₁ (x+y) + ht₁ (x-y) = 2*ht₁ x + 2*ht₁ y)
    (r : I → W₁.Point) (marks₀ : ∀ i, Labels WindowLabels i → W₁.Point) (h₀ h₁ : ℝ)
    (diff₀ : ∀ P, |hΩ (markedX P) - 2 * ht₀ P| ≤ h₀)
    (diff₁ : ∀ P, |hΩ (markedX P) - 2 * ht₁ P| ≤ h₁)
    (height : (markedShort (g₂ true) (g₃ true)).Point → ℝ) (cost : ℝ)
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
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (hpn : ‖(p : L)‖ = (p : ℝ)⁻¹) (src₀ src₁ : (K →ₐ[ℚ] ℂ) → ArchGridsSource)
    (anchors : ∀ σ i, (src₁ σ).Anchor (upperMarks (I:=I) i)) :
    ∃ M' : ℕ, 0 < M' ∧ ∀ R₀ : ℕ, 0 < R₀ → M' ∣ R₀ →
    ∃ Csample : ℝ, 0 ≤ Csample ∧
    ∀ {F Z : Type} [Field F] [NumberField F] [Algebra K F] [FiniteDimensional K F] [Algebra F ℂ] [AddCommGroup Z],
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
    (base : I → Z →+ A₁)
    (proj : ∀ z : killedBy N Z, ∀ i, base i z.val = (β₁.symm ((basis z).1 i)).val)
    [∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).IsElliptic]
    (φ₀ : A₀ →+ Point ((markedShort (g₂ false) (g₃ false)).baseChange F))
    (φ₁ : A₁ →+ Point ((markedShort (g₂ true) (g₃ true)).baseChange F))
    (inj₀ : Function.Injective φ₀) (inj₁ : Function.Injective φ₁)
    (mark : ∀ i, WindowLabels i → A₁)
    (hn : ∀ i j, (2:ℕ) • φ₁ (mark i j) ≠ 0)
    (hu : ∀ i j, markedX (φ₁ (mark i j)) = algebraMap K F (u i j))
    (ht : ∀ i j, markedY (φ₁ (mark i j)) = algebraMap K F (t i j))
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
    (lift : ∀ i j, Z →+ T i j)
    (f : F →+* UΩ) (model₀ : (((markedShort (g₂ false) (g₃ false)).baseChange F).map f).toAffine = W₀)
    (model₁ : (((markedShort (g₂ true) (g₃ true)).baseChange F).map f).toAffine = W₁)
    (hbaseΩ : ∀ i, abscissaLift f model₁ (φ₁ (M₁.E.project _
      (restrictPoints M₁.E.total (fieldPointArrow K F) (Rvec i)))) = r i)
    (hP : ∀ i l, abscissaLift f model₁ (φ₁ (mark i l)) = marks₀ (.inl i) l),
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
      ∀ hF : W.Point → ℝ, (∀ a, hF (j a) = height a) → (∀ x, 0 ≤ hF x) →
        (∀ (n : ℕ) x, hF (n • x) = (n : ℝ)^2 * hF x) →
        (∀ x y, hF (x+y) + hF (x-y) = 2*hF x + 2*hF y) →
        (∀ x, affineHeight (fun _ : Unit => markedX x) ≤ 2*hF x + cost) →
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
    ∀     (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) (βbase : I → Fin 2 → ℂ) (gammaMark : PairIndex I → ℂ)
    (charts : Idx → EllipticChart (Labels WindowLabels)) (periods : Idx → FW.Periods)
    (imag : K) (g : Idx → K) (Y : ∀ i, Labels WindowLabels i → K) (τ : F →ₐ[ℚ] ℂ)
    {q : ℕ} 
    {pole : ℕ} (hpole : Fintype.card Blk*pole*q ≤ N^2)
    (hq : Fintype.card Blk*(1+15*(∑ i, Fintype.card (WindowLabels i))+15*(∑ i, Fintype.card (WindowLabels i)))*q ≤ N^2)
    ,
    let vec := ManyNodeVectorModel.vector M₀ M₁ β₀ β₁ pv
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A₀) (b : Fin 2 → A₁) =>
      hpMarkedTor pr κ sec hsec (fun i j => lift i j) r z (fun _ => b)
    ChainDoubleInput P₀ Q hQ basis β₀ β₁ idx Ω₀ Ω βbase gammaMark charts periods imag g Y
      (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
      (fun z i => base i z) mark φ₀ φ₁ vec tor τ →
    1 ≤ pole →
    (∀ i : I, Fintype.card (Option (Bool × upperMarks i)) ≤ pole) →
    (∀ w : InfinitePlace F,
      let σ := (w.embedding.comp inc).toRatAlgHom
      Nonempty ((src₀ σ).Embed M₀ w.embedding (fun y => markedX (φ₀ y))) ∧
      ∃ emb : (src₁ σ).Embed M₁ w.embedding (fun y => markedX (φ₁ y)),
      ∃ (iota : W.Point →+ (src₁ σ).T) (lg : W.Point → ℂ),
      (∀ a, (src₁ σ).π (lg a) = iota a) ∧
      (∀ a b d, w.embedding ((D.μ a b d).toMul : F) =
        sigmaMultiply (src₁ σ).S (lg a) (lg b) (lg d)) ∧
      (∀ a, iota (φ a) = emb.emb a) ∧
      (∀ i k, iota (j (ground (pr₀ i k (x₀ i k)))) = (src₁ σ).π ((anchors σ i).z k)) ∧
      (∀ i k, iota (j (qBase i k)) = (src₁ σ).π ((anchors σ i).w k)) ∧
      (∀ i, emb.mapV (restrictPoints M₁.E.total (fieldPointArrow K F) (Rvec i)) =
        (src₁ σ).expV ((anchors σ i).Z,(anchors σ i).W))) →
    let recv := receivingPlaces F place
    ChainNodeReal idx.symm charts Ω₀ Ω βbase gammaMark periods g Y imag P₀ Q hQ basis β₀ β₁
      (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true)) τ q
      (Fintype.card Blk + 15 * ∑ i, Fintype.card (WindowLabels i)) x Csample recv := by
  classical
  let c := fun (σ : K →ₐ[ℚ] ℂ) (i : I) (k : upperMarks i) =>
    σ (markedCoordinate (pr₀ i k) (κ₀ i k) (s₀ i k) (hs₀ i k) (x₀ i k) : K)
  let param := fun (σ : K →ₐ[ℚ] ℂ) (i : I) (k : upperMarks i) => σ (-2*u i k/t i k)
  choose Cm Lm Hm _ _ _ runM using fun a : (K →ₐ[ℚ] ℂ) × I =>
    (src₁ a.1).marked M₁ (anchors a.1 a.2) (c a.1 a.2) (param a.1 a.2)
  choose Cb Lb _ _ runB using fun σ => (src₁ σ).pure M₁
  choose Ca La _ _ runA using fun σ => (src₀ σ).pure M₀
  let pM := fun a => max (max (Cm a) (Lm a)) (Hm a)
  let pP := fun σ => max (max (Cb σ) (Lb σ)) (max (Ca σ) (La σ))
  obtain ⟨H,hH⟩ := (Set.finite_range (Sum.elim pM pP)).bddAbove
  let U₀ := max 1 H
  have upper (x) : Sum.elim pM pP x ≤ U₀ := (hH (Set.mem_range_self x)).trans (le_max_right _ _)
  have hu₀ : 1 ≤ U₀ := le_max_left _ _
  have hpos : 0 ≤ U₀ := zero_le_one.trans hu₀
  obtain ⟨M',hm,run⟩ := chainNodePricedModel (I:=I) (d:=d) L M integral g₂ g₃ eq₂ eq₃ u t M₀ M₁ Rvec
    W₀ W₁ hΩ hhΩ norm ht₀ ht₁ par₀ par₁ r marks₀ h₀ h₁ diff₀ diff₁ height cost
    E qBase origin hmarks hord H₀ ground T₀ pr₀ κ₀ s₀ hs₀ x₀ disc iotaMap quotient h
    exactness logBase law realize simple ode p hpn U₀ U₀ U₀ hpos hpos hu₀
  refine ⟨M',hm,?_⟩
  intro R₀ hR hdiv
  obtain ⟨Csample,hs,finish⟩ := run R₀ hR hdiv
  refine ⟨Csample,hs,?_⟩
  intro F Z _ _ _ _ _ _ A₀ A₁ _ _ _ N _ x idx cop place _ _ heq
    P₀ Q hQ basis β₀ β₁ base proj _ φ₀ φ₁ inj₀ inj₁ mark hn hu ht
    pv hRvec hbase compat₀ compat₁ T _ pr κ sec hsec lift f model₀ model₁ hbaseΩ hP inc j W D iotaMap' log'
    eqinc comm law' realize' nz hx hy hF hfbase nonneg scale par comparison φ inj cover coord proj' hμ hmark e tr
    hground he htpr htk hts Ω₀ Ω βbase gammaMark charts periods imag g Y' τ q pole hpole hq
    vec tor input hp hj embeds
  let R := ZMod N × Z × (Fin 2 → A₀) × (Fin 2 → A₁)
  let valid := fun r : R => N • r.2.1 = r.1.val • P₀ ∧ (∀ j, N • r.2.2.1 j = 0) ∧ (∀ j, N • r.2.2.2 j = 0)
  refine finish x idx cop place heq P₀ Q hQ basis β₀ β₁ base proj φ₀ φ₁ inj₀ inj₁ mark hn hu ht
    pv hRvec hbase compat₀ compat₁ pr κ sec hsec lift f model₀ model₁ hbaseΩ hP D iotaMap' log'
    eqinc comm law' realize' nz hx hy hF hfbase nonneg scale par comparison φ inj cover coord proj' hμ hmark e tr
    hground he htpr htk hts Ω₀ Ω βbase gammaMark charts periods imag g Y' τ hpole hq input hp hj ?_ ?_ ?_
  · intro w i
    let σ := (w.embedding.comp inc).toRatAlgHom
    obtain ⟨emb,iota,lg,hlog,real,comm',hz,hw,hV⟩ := (embeds w).2
    have hbound : pM (σ,i) ≤ U₀ := upper (.inl (σ,i))
    obtain ⟨hCL,hH'⟩ := max_le_iff.mp hbound
    let πv : Z →+ M₁.E.ambientPoints F := (Pi.evalAddMonoidHom _ i).comp pv
    refine ArchRowGrid.mono (runM (σ,i) emb β₁ D iota lg hlog real φ (mark i) (T i)
      (pr i) (lift i) (κ i) (sec i) (hsec i) P₀
      (fun k => gridParameter (markedShort (g₂ true) (g₃ true)) (φ₁ (mark i k))) πv (base i)
      (fun z => hbase z i) (proj' i) (hμ i) comm' ?_ ?_ ?_ ?_ ?_
      valid (fun r => r.1) (fun r => r.2.1) (fun _ h => h.1))
      (max_le_iff.mp hCL).1 (max_le_iff.mp hCL).2 hH'
    · intro k
      rw [← comm',← proj' i k,← he,← htpr,hground]
      exact hz i k
    · intro k
      rw [← he,markedCoordinate_baseChange (pr₀ i k) (κ₀ i k) (s₀ i k) (hs₀ i k)
        (pr i k) (κ i k) (sec i k) (hsec i k) inc e (tr i k) (htk i k) (x₀ i k) (htpr i k _) (hts i k)]
      rfl
    · intro k
      change w.embedding _ = w.embedding (algebraMap K F (-2*u i k/t i k))
      apply congrArg w.embedding
      rw [gridParameter,map_div₀,map_mul,map_neg,map_ofNat,← hu,← ht]
      cases φ₁ (mark i k) <;> rfl
    · intro k
      rw [← comm',hmark]
      exact hw i k
    · change emb.mapV (pv P₀ i) = _
      rw [hRvec]
      exact hV i
  · intro w l
    let σ := (w.embedding.comp inc).toRatAlgHom
    obtain ⟨emb,_⟩ := (embeds w).2
    have hbound : pP σ ≤ U₀ := upper (.inr σ)
    obtain ⟨hc,hl⟩ := max_le_iff.mp (max_le_iff.mp hbound).1
    exact (runB σ emb β₁ valid (fun r => r.2.2.2 l) (fun _ h => h.2.2 l)).mono hc hl le_rfl
  · intro w l
    let σ := (w.embedding.comp inc).toRatAlgHom
    obtain ⟨emb⟩ := (embeds w).1
    have hbound : pP σ ≤ U₀ := upper (.inr σ)
    obtain ⟨hc,hl⟩ := max_le_iff.mp (max_le_iff.mp hbound).2
    exact (runA σ emb β₀ valid (fun r => r.2.2.1 l) (fun _ h => h.2.1 l)).mono hc hl le_rfl
#print axioms chainNodeArchGrids
end Q484.JointCrystal
