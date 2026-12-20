import Q484.JointCrystal.ManyPairWideInstalled
import Q484.JointCrystal.ManyPairLetters
import Q484.SingleCrystal.ChainWideInstalled
import Q484.SingleCrystal.ChainInstalled
namespace Q484.JointCrystal
open Q484.PositiveSection
open Q484.Quant Q484.Spectral Q484.MovingCompare Q484.Corners
open Q484.Upper Q484.Height Q484.Crystal Q484.General
open Q484.Main (sampledIndex integralSolutions)
open Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 400000
set_option Elab.async false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false



theorem manyPairWindowInstalled {I : Type} [Fintype I]
    [DecidableEq I] {d n : ℕ}
    (h : Fin d ≃ Q484.CrystalFull.Letter I)
    (u : Q484.CrystalFull.Frame ℂ) (v₀ : I → Q484.CrystalFull.Frame ℂ) (hu : u.det ≠ 0) (hv : ∀ i, (v₀ i).det ≠ 0)
    
    {e : Fin (2*n) → Q484.CrystalFull.Letter I}
    {initial : Set ((Fin (2*n) → Q484.CrystalFull.Letter I) → ℤ)}
    {p b : ℕ} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e (Q484.CrystalFull.pairColumn n u v₀)
      initial (2*n) p b (d^(2*n)) r (j r) (q r) (pool r))
    (hk : 2 ≤ (2*n)) {a : ℝ} (ha : 0 < a) (hchoose : b = 100*(d^(2*n))*(2*n)) (ha'₀ : a = 1/(b:ℝ)) (C z : ℝ) (d₀ exponent cc : ℕ)
    (hd₀ : 2 ≤ d₀) (hde : d₀ ≤ exponent+135) (he : 3*(10*z)+4 ≤ ((exponent+135:ℕ):ℝ)) (hz : 2*(((2*n:ℕ):ℝ)+65) ≤ z) (hz' : ((d₀+10:ℕ):ℝ) ≤ 10*z) :
    ∀ᶠ r in atTop,
      let F := stageSystem (Q484.CrystalFull.pairColumn n u v₀) initial (d^(2*n)) (level b (d^(2*n))) (cutoff b) r (j r)
      let P := pool r
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      let N := m^(2*n)
      let R := smoothR m
      let β := Fin ⌈X m^3⌉₊
      ∀ [NeZero N] [Nonempty β] {K K₀ : Type} [Field K₀] [NumberField K₀]
        [Field K] [NumberField K] [Algebra K₀ K] [IsScalarTower ℚ K₀ K]
        [FiniteDimensional K₀ K] [IsGalois K₀ K] [Fintype (K ≃ₐ[K₀] K)],
      ∀ [∀ l : ↥P, Fact l.val.Prime] (haux : q r ∣ N) (hd : ∀ l : ↥P, l.val ∣ N)
        (W : ∀ l : ↥P, Submodule (ZMod l.val) ((Fin (2*n) → Q484.CrystalFull.Letter I) → ZMod l.val))
        (hc : ∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (W l))
        (f : ∀ l : ↥P, W l →ₗ[ZMod l.val] reducedEquationLattice l.val F),
      let S₀ := samplingSubgroup e P haux hd (fun l => pulledGraph (hc l) (f l))

      ∀ (σ : (K ≃ₐ[K₀] K) →* CoordinateAut (Fin (2*n) → Q484.CrystalFull.Letter I) N),
      let t := Scales.count b r (j r)
      let y := window b r (j r)
      let event := fun g => complementEvent (fun l : ↥P => reducedEquationLattice l.val F) W hc
        (fun l => reduceRepresentation (hd l) σ) t g f
      0 < t → 0 < y → (∀ l ∈ P, y ≤ l) →
      ∀ (deg : ℕ),
      Module.finrank ℚ K ≤ m^deg →
      |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^deg)^(Module.finrank ℚ K) →
      ManyPairWindowLetters h u v₀ a C d₀ exponent cc m D S₀ σ event →
      Nonempty (OrbitStream event (auxU (2*n) m) m deg ((m:ℝ)*R^((exponent+135:ℕ):ℝ)) R (precision a m D)) := by
  filter_upwards [manyPairWideInstalled h u v₀ hu hv hb hs hk ha hchoose ha'₀ C z (windowPhysicalDegree d₀) d₀ exponent cc (le_max_left _ _) (by unfold windowPhysicalDegree; omega) he hz hz'] with r box
  intro F P m D N R β nz ne K K₀ _ _ _ _ _ _ _ _ _
  intro primes haux hd W hc f S₀ σ t y event ht hy hl deg hK hdisc letters
  apply letters
  intro P₀ _ _ G full X₀ Ξ P₁ W₀ T budget δ fs τ ii hii
  exact box (K := K) (K₀ := K₀) P₀ haux hd W hc f σ ht hy hl τ ii deg hii hK hdisc

#print axioms manyPairWindowInstalled
end Q484.JointCrystal



