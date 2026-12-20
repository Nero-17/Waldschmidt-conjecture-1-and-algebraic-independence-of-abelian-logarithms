import Q484.JointCrystal.ManyPairAtlasDenCorrected22
import Q484.PositiveSection.LetterRates
namespace Q484.JointCrystal
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.CompareFull Q484.Mixed Q484.Local Q484.Arch Q484.Readout
open Q484.Tensor Q484.Criterion MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 12000
set_option maxRecDepth 8192
variable {k d N : ℕ} [NeZero N] {β G K Vars Place : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)

local notation "Rows" => (Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀)))
local notation "X₀" => (JetIndex d J₀ × G)

theorem manyPairAtlasRateDen22
    (poly : Place → BoundedFrequency d m → G → (Fin d → ℕ) → MvPolynomial Vars K)
    (π : Place → Equiv.Perm X₀) (mask : Place → BoundedFrequency d m → Finset X₀)
    (corr : Matrix X₀ X₀ K) (lift : Place → BoundedFrequency d m → Matrix X₀ X₀ K)
    {D : Ideal (𝓞 K)} (hd : D ≠ ⊥) {price : ℝ} (hprice : normalizedLogNorm D ≤ price)
    (hpoly : ∀ v u y t, (∑ i,t i) ≤ J₀ → gridIdealClear D (poly v u y t))
    {Base Ξ : Type} [Field Base] [NumberField Base] [Algebra Base K]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (Z : Ξ → Matrix X₀ X₀ K) {W : ℝ}
    (rate : Q484.PositiveSection.letterRates prime place W
      (fun i : Option Ξ => Option.elim i 1 Z * corr))
    (p e : ℕ) (hp : 0 < p)
    (hlift : ∀ v u i j, ∃ t : 𝓞 K, ((p^(2*e):ℕ):K) * lift v u i j = algebraMap (𝓞 K) K t)
    {c : ℕ} (hc : 0 < c) (hw : ∀ i, clearsGrid c (w i)) (hroot : ζ ^ N = 1) :
    let repl := fun v u => eraseRows (mask v u) (waveShear (π v) (productJet J₀ (poly v u))) *
      (waveShear (π v) corr).map (MvPolynomial.C : K →+* MvPolynomial Vars K) + (lift v u).map MvPolynomial.C

    let T := J + full.card * (m-1)
    let n := Fintype.card (Fin k × β → G) * c ^ T * T.factorial
    (∀ (σ : K →ₐ[ℚ] ℂ) i j, ‖σ (corr i j)‖ ≤ (2:ℝ)^W) ∧
    ∃ den : Ideal (𝓞 K),
    den ≠ ⊥ ∧ normalizedLogNorm den ≤
      price + W * Real.log 2 + 2 * e * Real.log p + Real.log (n:ℝ) ∧
    ∀ (v : Place) (l : SingleAlphabet (Fin k × β) d m) (i j : Rows), gridIdealClear den (modelReplacement P full m J J₀ (fun _ => repl v) w χ ζ q l i j) := by
  intro repl T n
  obtain ⟨_,ha,C₀,hC₀,cost,hclear⟩ := rate
  have hcorr (i j : X₀) : IdealClears C₀ (corr i j) := by
    simpa only [Option.elim_none, Matrix.one_mul] using hclear none i j
  refine ⟨?_,?_⟩
  · intro σ i j
    have h := ha σ.toRingHom none i j
    simp only [Option.elim_none, Matrix.one_mul] at h
    exact h
  obtain ⟨den,nz,hn,good⟩ := manyPairAtlasDenCorrected22 P full m J J₀ w χ ζ q poly π mask
    corr lift hd hprice hpoly hC₀ hcorr p e hp hlift hc hw hroot
  exact ⟨den,nz,hn.trans (add_le_add (add_le_add (add_le_add le_rfl cost) le_rfl) le_rfl),good⟩

#print axioms manyPairAtlasRateDen22
end Q484.JointCrystal

