import Q484.JointCrystal.ManyPairJetPriced
import Q484.JointCrystal.ManyPairAtlasDen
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
theorem manyPairAtlasShiftPriced {S : Type} [Fintype S] [DecidableEq S] {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter S) (n : ℕ) (M : Option S → ManyNodeVectorModel K)
    (g₂ g₃ : Option S → K) {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) (a c : ℝ) :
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
      (p e b : ℕ), 0 < p → 0 < b → (∀ j, clearsGrid b (w j)) → ζ ^ N = 1 →
      ((1-corr).rank:ℝ)*smoothR m^31 ≤ (Fintype.card (JetIndex d J₀ × H):ℝ)*(2*(0:ℝ)) →
      (∀ v u x y, ∃ t : 𝓞 F, ((p^(2*e):ℕ):F) * lift v u x y = algebraMap (𝓞 F) F t) →
    let poly := fun v u z => manyPairSymbolicJet (denom labels)
      (manyPairSymbolicW h emb F (fun i => g₂ i.1)) (f v) (pt (decode z)) u
    let perm := fun v => productPerm d J₀ (shift v)
    let repl := fun v u => eraseRows (mask v u) (waveShear (perm v) (productJet J₀ (poly v u))) *
      (waveShear (perm v) corr).map (MvPolynomial.C : F →+* MvPolynomial V F) + (lift v u).map MvPolynomial.C
    let t := J + full.card * (m-1)
    let num := Fintype.card (Fin k × β₁ → H) * b ^ t * t.factorial
    ∃ den : Ideal (𝓞 F), den ≠ ⊥ ∧ normalizedLogNorm den ≤
      precision a m (Δ i) * smoothR m^(c+135) + 2*e*Real.log p + Real.log (num:ℝ) ∧
      ∀ v l x y, gridIdealClear den (modelReplacement P full m J J₀ (fun _ => repl v) w χ ζ q₁ l x y) := by
  filter_upwards [manyPairJetPriced h n M g₂ g₃ scale a c] with i run
  intro m T N W nz F G _ _ _ _ he β φ inj compat q hq pts labels pt
  intro V Place H β₁ _ _ _ _ _ k emb f D J₀ den₀ hprice hD hJ hden hd hf
  let family := fun z : Place × BoundedFrequency d m => f z.1 z.2
  let I : Ideal (𝓞 F) := Ideal.span {(den₀ : 𝓞 F)}
  have hi : I ≠ ⊥ := natCast_span_ne_bot hden
  have hp : normalizedLogNorm I ≤ Real.log den₀ := (normalizedLogNorm_natCast (K:=F) den₀).le
  have hclear (v : Place) (u : BoundedFrequency d m) (r : _) :
      IdealClears I (algebraMap K F ((f v u).coeff r)) := by
    apply idealClears_natCast
    have hh := hf v u r
    rw [MvPolynomial.coeff_C_mul] at hh
    have hint : IsIntegral ℤ (algebraMap K F ((den₀ : K) * (f v u).coeff r)) :=
      IsIntegral.map (algebraMap K F).toIntAlgHom (show IsIntegral ℤ _ from hh)
    rw [map_mul,map_natCast] at hint
    exact hint
  obtain ⟨L,nzL,hn,clear⟩ := run β φ inj compat q hq pts emb family D J₀ I (Real.log den₀) hprice hD hJ
    hi hp (fun z => hd _ _) (fun z => hclear _ _)
  intro P _ _ full J w χ ζ q₁ shift decode mask corr lift p e b hpos hb hw hζ ht hlift
  intro poly perm repl t num
  exact manyPairAtlasDen P full m J J₀ w χ ζ q₁ poly perm mask corr lift nzL hn
    (fun v u z => clear (v,u) (decode z)) _ (smoothR_pos m) ht p e hpos hlift hb hw hζ

#print axioms manyPairAtlasShiftPriced
end Q484.JointCrystal


