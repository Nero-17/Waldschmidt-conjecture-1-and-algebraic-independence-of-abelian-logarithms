import Q484.JointCrystal.ManyPairAtlasShiftBound
import Q484.JointCrystal.ManyPairCommonSlack
import Q484.SingleCrystal.ManyPairTaylorIntegral
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4300000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
open Q484.Height.SigmaPeriods Q484.Height Q484.Crystal WeierstrassCurve.Affine Real
variable {K : Type} [Field K] [NumberField K]

open Q484.Scales Filter Finset

open Q484.Smooth Q484.HeightGrid
open Q484.Corners Q484.Compression Q484.General Q484.TraceNext Q484.Mixed Q484.CompareFull Q484.Arch
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 8192
open Q484.CrystalFull
theorem manyPairTaylorShiftBound {S : Type} [Fintype S] [DecidableEq S] {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter S) (n : ℕ) (M : Option S → ManyNodeVectorModel K)
    (g₂ g₃ : Option S → K) {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) (a r : ℝ) (ha : 0 < a) (c₀ : ℕ) (hr : (c₀:ℝ)+4+136 ≤ r)
    (A₁ B₁ : Option S → Polynomial K) (u₁ : K) (w₀ : ℝ) (k₀ : ℕ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let c := (c₀:ℝ)+4
    let T := precision a m (Δ i) * smoothR m^c
    let N := m^(2*n)
    let W := fun i => markedShort (g₂ i) (g₃ i)
    ∀ [NeZero N] {F G : Type} [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
      [he : ∀ i, ((W i).baseChange F).IsElliptic]
      (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
      (φ : ∀ i, (M i).A.pointsOver F →+ Point ((W i).baseChange F))
      (inj : ∀ i, Function.Injective (φ i))
      (compat : ∀ i z x y h, φ i z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ U K 2, pivotRatios (M i).e 2 z hy = ![x,y,1])
      (q : ∀ i, killedBy N ((W i).baseChange F).Point → killedBy N ((M i).A.pointsOver F))
      (hq : ∀ i p, φ i (q i p).val = p.val)
      (pts : G → ManyNodePoints W F N),
    let labels := fun _ : Option S × Fin 2 => Empty
    let pt := fun y => point (manyPairValid pts y) (manyPairValues pts (manyPairVectorFamily M W β q pts) y)
    ∀ {V Place H β₁ : Type} [Group H] [Fintype H] [DecidableEq H] [Fintype β₁] [DecidableEq β₁]
      {k : ℕ} (emb : S × Fin 5 → V)
      (f : Place → BoundedFrequency d m → MvPolynomial ((Option S × Fin 2) × Fin 3) K)
      (D J₀ den₀ : ℕ),
      let prec := precision a m (Δ i)
      let cost := prec * smoothR m ^ (c₀:ℝ)
      let cut := ⌈prec * smoothR m ^ ((c₀:ℝ)+2)⌉₊
      Real.log den₀ ≤ cost → (D:ℝ) ≤ cost → (J₀:ℝ) ≤ T →
      0 < den₀ → (∀ v u, (f v u).totalDegree ≤ D) →
      (∀ v u, MvPolynomial.C (den₀:K) * f v u ∈ Q484.CrystalFull.jetIntegral _ (integralClosure ℤ K).toSubring) →
      (∀ v u (ψ : K →+* ℂ), Real.log (max 1 (simplexMass (MvPolynomial.map ψ (f v u)))) ≤ cost) →
      let q₀ := fun v u => MvPolynomial.rename (manyPairJetRename S)
        (jetManyTransport Prod.fst A₁ B₁ (f v u) u₁ cut)
    ∀ (P : (↥(allSelections (Fin k) (β₁ × Fin d)) → ZMod N) → Prop)
      [Fintype (Subtype P)] [DecidableEq (Subtype P)]
      (full : Finset (↥((fullSelectionIndices (Fin k) (β₁ × Fin d))ᶜ) ⊕ (Fin k → β₁))) (J : ℕ)
      (w : (Fin k → Fin d) → MvPolynomial V F)
      (χ : (Fin k × β₁) → H → H →* Fˣ) (ζ : F) (q₁ : (Fin k × β₁) → H → Fin d → ZMod N)
      (shift : Place → Equiv.Perm H) (decode : H → G)
      (mask : Place → BoundedFrequency d m → Finset (JetIndex d J₀ × H))
      (corr : Matrix (JetIndex d J₀ × H) (JetIndex d J₀ × H) F)
      (lift : Place → BoundedFrequency d m → Matrix (JetIndex d J₀ × H) (JetIndex d J₀ × H) F)
      (p b : ℕ) (localM : ℝ), 1 < p → 0 < b → (∀ j, clearsGrid b (w j)) → ζ ^ N = 1 →
      ((1-corr).rank:ℝ)*smoothR m^31 ≤ (Fintype.card (JetIndex d J₀ × H):ℝ)*(2*(0:ℝ)) →
      1 ≤ precision a m (Δ i) → Real.log b ≤ smoothR m →
      0 ≤ localM → localM ≤ (m:ℝ)*smoothR m^(w₀+1)*((k₀:ℝ)+1) →
      Real.log p ≤ precision a m (Δ i) * smoothR m^(c+135) →
      ((Fintype.card (Fin k × β₁ → H) * (J + full.card * (m-1)).factorial : ℕ):ℝ) ≤
        (2:ℝ)^localM →
      let e := ⌈localM / (Real.log p / Real.log 2)⌉₊
      (∀ v u x y, ∃ t : 𝓞 F, ((p^(2*e):ℕ):F) * lift v u x y = algebraMap (𝓞 F) F t) →
    let poly := fun v u z => manyPairSymbolicJet (denom labels)
      (manyPairSymbolicW h emb F (fun i => g₂ i.1)) (q₀ v) (pt (decode z)) u
    let perm := fun v => productPerm d J₀ (shift v)
    let repl := fun v u => eraseRows (mask v u) (waveShear (perm v) (productJet J₀ (poly v u))) *
      (waveShear (perm v) corr).map (MvPolynomial.C : F →+* MvPolynomial V F) + (lift v u).map MvPolynomial.C


    ∃ den : Ideal (𝓞 F), den ≠ ⊥ ∧ normalizedLogNorm den ≤
      precision a m (Δ i) * smoothR m^r * Real.log 2 ∧
      ∀ v l x y, gridIdealClear den (modelReplacement P full m J J₀ (fun _ => repl v) w χ ζ q₁ l x y) := by
  have hc₀ : 0 ≤ (c₀:ℝ)+4 := by positivity
  filter_upwards [manyPairAtlasShiftBound h n M g₂ g₃ scale a ((c₀:ℝ)+4) r hc₀ hr,
    manyPairTaylorIntegral A₁ B₁ u₁ scale ha c₀, manyPairCommonSlack scale ha k₀ w₀,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i run tay slack hR
  intro m c T N W nz F G _ _ _ _ he β φ inj compat q hq pts labels pt
  intro V Place H β₁ _ _ _ _ _ k emb f D J₀ den₀ prec cost cut hprice hD hJ hden hd hf hmass q₀
  intro P _ _ full J w χ ζ q₁ shift decode mask corr lift p b localM hpos hb hw hζ ht
  intro hp hc hm hM hlog hright e hlift
  have hMP : localM ≤ prec := hM.trans slack.2.2.2
  have hM' : localM ≤ prec * smoothR m ^ (c+135) := hMP.trans
    (le_mul_of_one_le_right (hm.trans hMP) (Real.one_le_rpow hR (by unfold c; positivity)))
  have hright' := hright.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hMP)
  obtain ⟨den,hden',hprice',hD',hclear,hdegree,_⟩ := tay f D den₀ hden hD hprice hd hf hmass
  exact run β φ inj compat q hq pts emb q₀ _ J₀ den hprice' hD' hJ hden' hdegree hclear
    P full J w χ ζ q₁ shift decode mask corr lift p b localM hpos hb hw hζ ht hp hc hm hM' hlog hright' hlift
#print axioms manyPairTaylorShiftBound
end Q484.JointCrystal
