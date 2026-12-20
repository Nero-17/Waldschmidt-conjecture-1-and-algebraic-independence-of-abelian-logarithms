import Q484.JointCrystal.ManyPairAtlasShiftPriced
import Q484.JointCrystal.ManyPairAtlasBudget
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
theorem manyPairAtlasShiftBound {S : Type} [Fintype S] [DecidableEq S] {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter S) (n : ℕ) (M : Option S → ManyNodeVectorModel K)
    (g₂ g₃ : Option S → K) {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) (a c r : ℝ) (hc₀ : 0 ≤ c) (hr : c + 136 ≤ r) :
    ∀ᶠ i in atTop,
    let m := seq i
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
      (f : Place → BoundedFrequency d m → MvPolynomial (Unit × Q484.Height.MarkedProjection.P labels) K)
      (D J₀ den₀ : ℕ),
      Real.log den₀ ≤ T → (D:ℝ) ≤ T → (J₀:ℝ) ≤ T →
      0 < den₀ → (∀ v u, (f v u).totalDegree ≤ D) →
      (∀ v u, MvPolynomial.C (den₀:K) * f v u ∈ Q484.CrystalFull.jetIntegral _ (integralClosure ℤ K).toSubring) →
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
      0 ≤ localM → localM ≤ precision a m (Δ i) * smoothR m^(c+135) →
      Real.log p ≤ precision a m (Δ i) * smoothR m^(c+135) →
      ((Fintype.card (Fin k × β₁ → H) * (J + full.card * (m-1)).factorial : ℕ):ℝ) ≤
        (2:ℝ)^(precision a m (Δ i)) →
      let e := ⌈localM / (Real.log p / Real.log 2)⌉₊
      (∀ v u x y, ∃ t : 𝓞 F, ((p^(2*e):ℕ):F) * lift v u x y = algebraMap (𝓞 F) F t) →
    let poly := fun v u z => manyPairSymbolicJet (denom labels)
      (manyPairSymbolicW h emb F (fun i => g₂ i.1)) (f v) (pt (decode z)) u
    let perm := fun v => productPerm d J₀ (shift v)
    let repl := fun v u => eraseRows (mask v u) (waveShear (perm v) (productJet J₀ (poly v u))) *
      (waveShear (perm v) corr).map (MvPolynomial.C : F →+* MvPolynomial V F) + (lift v u).map MvPolynomial.C


    ∃ den : Ideal (𝓞 F), den ≠ ⊥ ∧ normalizedLogNorm den ≤
      precision a m (Δ i) * smoothR m^r * Real.log 2 ∧
      ∀ v l x y, gridIdealClear den (modelReplacement P full m J J₀ (fun _ => repl v) w χ ζ q₁ l x y) := by
  filter_upwards [manyPairAtlasShiftPriced h n M g₂ g₃ scale a c,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 16)] with i run hR
  intro m T N W nz F G _ _ _ _ he β φ inj compat q hq pts labels pt
  intro V Place H β₁ _ _ _ _ _ k emb f D J₀ den₀ hprice hD hJ hden hd hf
  intro P _ _ full J w χ ζ q₁ shift decode mask corr lift p b localM hpos hb hw hζ ht
  intro hp hc hm hM hlog hright e hlift poly perm repl
  obtain ⟨den,hn,price,clear⟩ := run β φ inj compat q hq pts emb f D J₀ den₀
    hprice hD hJ hden hd hf P full J w χ ζ q₁ shift decode mask corr lift p e b
    (Nat.zero_lt_of_lt hpos) hb hw hζ ht hlift
  exact ⟨den,hn,price.trans (manyPairAtlasBudget Fintype.card_pos hb hp hR hc hright
    hpos hm hc₀ hr hM hlog),clear⟩

#print axioms manyPairAtlasShiftBound
end Q484.JointCrystal
