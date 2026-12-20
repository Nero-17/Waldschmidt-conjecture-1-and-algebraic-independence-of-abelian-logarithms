import Q484.SignedFull.DirectPsiWindowSigmaOne
import Q484.SingleCrystal.ChainNodeSigmaLog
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
theorem chainNodeWindowCommonSigma {UΩ : Type} [Field UΩ] {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {G : Type} [AddCommGroup G] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L]
    (M : Bool → WeierstrassCurve K) [∀ i, (M i).IsElliptic]
    (integral : ∀ i, ‖algebraMap K L (M i).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M i).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₆‖ ≤ 1)
    (g₂ g₃ : Bool → K) (eq₂ : ∀ i, g₂ i = (M i).c₄/12) (eq₃ : ∀ i, g₃ i = (M i).c₆/216)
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
    (qBase : ∀ i, WindowLabels i → (markedShort (g₂ true) (g₃ true)).Point) {H : Type} [AddCommGroup H]
    (read : (markedShort (g₂ true) (g₃ true)).Point →+ H) (P : I → H)
    (ind : LinearIndependent ℤ P) (mult : I → ℤ) (hmult : ∀ i, mult i ≠ 0)
    (readEq : ∀ i k, read (qBase i k) = mult i • P k.val) (H₀ : Type) [AddCommGroup H₀] (ground : H₀ →+ (markedShort (g₂ true) (g₃ true)).Point)
    (T₀ : ∀ i, WindowLabels i → Type) [∀ i k, AddCommGroup (T₀ i k)]
    (pr₀ : ∀ i k, T₀ i k →+ H₀) (κ₀ : ∀ i k, (pr₀ i k).ker ≃+ Additive Kˣ)
    (s₀ : ∀ i k, H₀ → T₀ i k) (hs₀ : ∀ i k a, pr₀ i k (s₀ i k a) = a)
    (x₀ : ∀ i k, T₀ i k)
    {S A X Y ζ : ℂ → ℂ} (disc : SlopeDisc S A X Y ζ ⊤)
    (iotaMap : (markedShort (g₂ true) (g₃ true)).Point →+ G) (quotient : ℂ →+ G)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, quotient z = 0 ↔ ∃ a, Λ a = z)
    (logBase : (markedShort (g₂ true) (g₃ true)).Point → ℂ) (law : ∀ a, quotient (logBase a) = iotaMap a)
    (zeros : ∀ z, S z = 0 ↔ quotient z = 0)
    (hx₀ : ∀ a z, quotient z = iotaMap a → a ≠ 0 → algebraMap K ℂ (markedX a) = X z)
    (hy₀ : ∀ a z, quotient z = iotaMap a → a ≠ 0 → algebraMap K ℂ (markedY a) = Y z)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap K ℂ (g₂ true) / 2)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (hpn : ‖(p : L)‖ = (p : ℝ)⁻¹) (Carch Larch Harch : ℝ)
    (hc : 0 ≤ Carch) (hl : 0 ≤ Larch) (hh : 1 ≤ Harch) :
    ∃ M' : ℕ, 0 < M' ∧ ∀ R₀ : ℕ, 0 < R₀ → M' ∣ R₀ →
    ∃ Csample : ℝ, 0 ≤ Csample ∧
    ∀ {F Z : Type} [Field F] [NumberField F] [Algebra K F] [FiniteDimensional K F] [Algebra F ℂ] [IsScalarTower K F ℂ] [AddCommGroup Z],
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
    (hu : ∀ i j, markedX (φ₁ (mark i j)) = algebraMap K F (markedX (qBase i j)))
    (ht : ∀ i j, markedY (φ₁ (mark i j)) = algebraMap K F (markedY (qBase i j)))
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
    let j := abscissaPoint (markedShort (g₂ true) (g₃ true)) inc
    let W := ((markedShort (g₂ true) (g₃ true)).baseChange F).toAffine
    ∀ (iotaMap' : W.Point →+ G) (log' : W.Point → ℂ),
      (∀ a, iotaMap' (j a) = iotaMap a) → (∀ a, quotient (log' a) = iotaMap' a) →
      Function.Injective iotaMap' →
      (∀ a z, quotient z = iotaMap' a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z) →
      (∀ a z, quotient z = iotaMap' a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y z) →
      ∀ hF : W.Point → ℝ, (∀ a, hF (j a) = height a) → (∀ x, 0 ≤ hF x) →
        (∀ (n : ℕ) x, hF (n • x) = (n : ℝ)^2 * hF x) →
        (∀ x y, hF (x+y) + hF (x-y) = 2*hF x + 2*hF y) →
        (∀ x, affineHeight (fun _ : Unit => markedX x) ≤ 2*hF x + cost) →
    Function.Surjective φ₁ →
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
    let R := ZMod N × Z × (Fin 2 → A₀) × (Fin 2 → A₁)
    let valid := fun r : R => N • r.2.1 = r.1.val • P₀ ∧ (∀ j, N • r.2.2.1 j = 0) ∧ (∀ j, N • r.2.2.2 j = 0)
    let V := fun r : R => vec r.1 r.2.1 r.2.2.1 r.2.2.2
    let Yrow := fun (r : R) (i : I) (j : upperMarks i) =>
      gridParameter (markedShort (g₂ true) (g₃ true)) (φ₁ (mark i j)) *
        tor r.1 r.2.1 r.2.2.1 r.2.2.2 (.inl i) j
    (∀ w : InfinitePlace F, ∀ i : I, ArchRowGrid w.embedding β₁ (fun y => markedX (φ₁ y))
      (mark i) valid (fun r => base i r.2.1) (fun r => V r (.inl i)) (fun r => Yrow r i)
      Carch Larch Harch (Fintype.card (Option (Bool × upperMarks i)))) →
    (∀ w : InfinitePlace F, ∀ j : Fin 2, ArchRowGrid w.embedding β₁ (fun y => markedX (φ₁ y))
      (fun k : Empty => k.elim) valid (fun r => r.2.2.2 j) (fun r => V r (.inr (true,j))) (fun _ k => k.elim)
      Carch Larch 1 1) →
    (∀ w : InfinitePlace F, ∀ j : Fin 2, ArchRowGrid w.embedding β₀ (fun y => markedX (φ₀ y))
      (fun k : Empty => k.elim) valid (fun r => r.2.2.1 j) (fun r => V r (.inr (false,j))) (fun _ k => k.elim)
      Carch Larch 1 1) →
    let recv := receivingPlaces F place
    ChainNodeWindowReal idx.symm charts Ω₀ Ω βbase gammaMark periods g Y imag P₀ Q hQ basis β₀ β₁
      (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true)) τ q
      (Fintype.card Blk + 15 * ∑ i, Fintype.card (WindowLabels i)) x Csample recv p (fun z i => base i z) mark φ₀ φ₁ vec tor := by
  obtain ⟨M',hm,run⟩ := chainNodeWindowSigmaOne (I:=I) (d:=d) L M integral g₂ g₃ eq₂ eq₃ M₀ M₁ Rvec
    W₀ W₁ hΩ hhΩ norm ht₀ ht₁ par₀ par₁ r marks₀ h₀ h₁ diff₀ diff₁ height cost
    qBase read P ind mult hmult readEq H₀ ground T₀ pr₀ κ₀ s₀ hs₀ x₀ disc iotaMap quotient h
    exactness logBase law zeros hx₀ hy₀ ode p hpn Carch Larch Harch hc hl hh
  refine ⟨M',hm,?_⟩
  intro R₀ hR hdiv
  obtain ⟨Csample,hs,finish⟩ := run R₀ hR hdiv
  refine ⟨Csample,hs,?_⟩
  intro F Z _ _ _ _ _ _ _ A₀ A₁ _ _ _ N _ x idx cop place _ _ heq
    P₀ Q hQ basis β₀ β₁ base proj _ φ₀ φ₁ inj₀ inj₁ mark hu ht
    pv hRvec hbase compat₀ compat₁ T _ pr κ sec hsec lift f model₀ model₁ hbaseΩ hP inc j W iotaMap' log'
    comm law' injι hx hy hF hfbase nonneg scale par comparison sur proj' hμ e tr
    hground he htpr htk hts Ω₀ Ω βbase gammaMark charts periods imag g Y' τ q pole hpole hq
    vec tor input hp hj R valid V Yrow gridM gridB gridA
  let iso := (chainNodeSigmaCast (F:=F) (g₂ true) (g₃ true)).choose
  have icoord := (chainNodeSigmaCast (F:=F) (g₂ true) (g₃ true)).choose_spec
  have back (a) : iso.symm (markedMapPoint inc (g₂ true) (g₃ true) a) = j a :=
    iso.symm_apply_eq.mpr (chainNodeSigmaLog (F:=F) (g₂ true) (g₃ true) a).symm
  have cx (a) : markedX a = markedX (iso.symm a) := by
    simpa only [show ∀ a, iso (iso.symm a) = a from iso.apply_symm_apply] using
      (show markedX (iso (iso.symm a)) = markedX (iso.symm a) from (icoord _).1)
  have cy (a) : markedY a = markedY (iso.symm a) := by
    rw [← (icoord (iso.symm a)).2]
    exact congrArg markedY (iso.apply_symm_apply a).symm
  refine finish x idx cop place heq P₀ Q hQ basis β₀ β₁ base proj φ₀ φ₁ inj₀ inj₁ mark hu ht
    pv hRvec hbase compat₀ compat₁ pr κ sec hsec lift f model₀ model₁ hbaseΩ hP
    (iotaMap'.comp iso.symm.toAddMonoidHom) (log' ∘ iso.symm) ?_ (fun a => law' _) (injι.comp iso.symm.injective)
    ?_ ?_ (hF ∘ iso.symm) ?_ (fun a => nonneg _) ?_ ?_ ?_ sur proj' ?_ e tr ?_ he htpr htk hts
    Ω₀ Ω βbase gammaMark charts periods imag g Y' τ hpole hq input hp hj gridM gridB gridA
  · intro a
    exact (congrArg iotaMap' (back a)).trans (comm a)
  · intro a z hz ha
    exact (congrArg (algebraMap F ℂ) (cx a)).trans (hx _ _ hz ((map_ne_zero_iff _ iso.symm.injective).mpr ha))
  · intro a z hz ha
    exact (congrArg (algebraMap F ℂ) (cy a)).trans (hy _ _ hz ((map_ne_zero_iff _ iso.symm.injective).mpr ha))
  · intro a
    exact (congrArg hF (back a)).trans (hfbase a)
  · intro n a
    simp only [Function.comp_apply,map_nsmul,scale]
  · intro a b
    simp only [Function.comp_apply,map_add,map_sub]
    exact par _ _
  · intro a
    rw [cx a]
    exact comparison _
  · intro i k a b
    refine (hμ i k a b).trans ?_
    change sigmaMultiply S (log' (φ₁ a)) (log' (φ₁ b)) (log' (φ₁ (mark i k))) =
      sigmaMultiply S (log' (iso.symm (iso (φ₁ a)))) (log' (iso.symm (iso (φ₁ b))))
        (log' (iso.symm (iso (φ₁ (mark i k)))))
    rw [iso.symm_apply_apply,iso.symm_apply_apply,iso.symm_apply_apply]
  · intro a
    exact (congrArg iso (hground a)).trans (chainNodeSigmaLog (F:=F) (g₂ true) (g₃ true) _)
#print axioms chainNodeWindowCommonSigma
end Q484.JointCrystal

