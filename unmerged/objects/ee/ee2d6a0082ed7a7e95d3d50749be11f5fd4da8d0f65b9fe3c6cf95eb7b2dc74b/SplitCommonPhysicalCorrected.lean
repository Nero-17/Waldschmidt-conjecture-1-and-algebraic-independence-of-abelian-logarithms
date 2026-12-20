import Q484.SignedFull.SplitCommonPhysicalNearby
import Q484.SignedFull.SeparatePrice
namespace Q484.TraceNext
open Q484.Upper Q484.Corners Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open Q484.Tensor Q484.Scales Q484.General Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open Q484.MovingCompare Q484.CompareFull Q484.Quant Q484.Spectral Real
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384


open Q484.Signed Q484.HeightGrid Q484.Crystal Q484.Height Q484.Division MvPolynomial NumberField IsDedekindDomain
open scoped NumberField
theorem splitCommonPhysicalCorrected {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (ha : 0 < exponent d k)
    (initial : ℕ → ℝ)
    (hi : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (seq i):ℝ)^(-c))) :
    ∀ᶠ i in atTop,
    let m := seq i
    let u := auxU k m
    40 ≤ u ∧ ∀ {E : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
      {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
      {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
      {direction : (Fin k → Fin d) → ℂ}
      {Ξ F : Type} [Field F] {τ : F →+* ℂ}
      {I : Type} [Fintype I] [DecidableEq I] {letters : Ξ → Matrix I I F}
      {H b N s : ℕ},
      Q484.CompareFull.Split.LocalizedLetters (deg i) E target power K Cside C S g direction τ I letters H b N s →


      ∀ {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
        [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
        {G L Z : Type} [Field G] [NumberField G] [Field L] [NumberField L] [Algebra L G] [Algebra L ℂ]
        (row col : J₀ → I₀) (r : ℕ) (f : MvPolynomial (MarkIndex I₀ J₀) ℚ)
        (a : MarkIndex I₀ J₀ → ℤ) (U : Matrix (Fin 2) (Fin 2) ℂ) (hu₁ : U.det ≠ 0)
        (modulus : ℂ) (hmodulus : modulus ≠ 0) (nodes : ℕ) (places : Finset Z)
        [Nonempty (↥places × (MarkParam I₀ J₀ → Fin nodes) × (G →ₐ[L] ℂ))]
        (P : Z → (sliceWords b s × sliceEndpoint H b N s) → sliceEndpoint H b N s →
          Word I₀ J₀ r → MvPolynomial (MarkParam I₀ J₀) G)
        (bound tol price radius : ℝ),
      let rank := ⌊(Fintype.card I:ℝ)/stationWeight (smoothR m) (initial i)⌋₊
      let cap := (2:ℝ)^((m:ℝ)^12)
      0 ≤ bound →
      (∀ j : MarkParam I₀ J₀ → Fin nodes, ‖gridTensor row col r U f a (some j)‖ + radius ≤ bound) →
      (∀ v ∈ places, ∀ (j : MarkParam I₀ J₀ → Fin nodes) (φ : G →ₐ[L] ℂ)
        (y : MarkPower I₀ J₀ r), ‖y‖ ≤ bound →
        ∃ ca ci : ℕ, physicalTileShape m (deg i) d k ca ci ∧
        RegisterModel (Fin H) (Fin ci) H b N s ca (m^11) rank cap cap tol
          (Matrix.of fun l k => correctedSite row col r a (φ.restrictScalars ℚ)
            U modulus hmodulus (canonicalFrame U hu₁) hu₁ j (P v l k) y)) →
      ∃ copies rep : ℕ, 0 < copies ∧ 0 < rep ∧ 0 < H ∧
        logb 2 ((copies:ℝ)*rep*H) ≤ ((b*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H b N s)) + 1/(u:ℝ)^201 ∧
        7 + 600*logb 2 u ≤ ((b*s:ℕ):ℝ)-logb 2 copies-2*logb 2 H ∧
        (rank:ℝ)/((copies:ℝ)*rep*H) ≤ ((u:ℝ)^500)⁻¹ ∧

        ∀ y : (MarkParam I₀ J₀ → Fin nodes) → MarkPower I₀ J₀ r,
        (∀ j, ‖gridTensor row col r U f a (some j) - y j‖ ≤ radius) →
        ∀ v ∈ places, ∀ (j : MarkParam I₀ J₀ → Fin nodes) (φ : G →ₐ[L] ℂ),
        RegisterModel (Fin H) (Fin rep) H b N s copies (m^14) rank cap (max cap price) tol
          (Matrix.of fun l k => correctedSite row col r a (φ.restrictScalars ℚ)
            U modulus hmodulus (canonicalFrame U hu₁) hu₁ j (P v l k) (y j)) := by
  filter_upwards [splitCommonPhysicalNearby hm hdeg hr hlg hk hd ha initial hi] with i dim
  refine ⟨dim.1,?_⟩
  intro E target power K Cside C S g direction Ξ F _ τ I _ _ letters H b N s hlocal
    I₀ J₀ _ _ _ _ _ _ G L Z _ _ _ _ _ _ row col r f a U hu₁ modulus hmodulus nodes places
    _ P bound tol price radius rank cap hb ht hreg
  let family := fun z : ↥places × (MarkParam I₀ J₀ → Fin nodes) × (G →ₐ[L] ℂ) =>
    fun y : MarkPower I₀ J₀ r => Matrix.of fun l k => correctedSite row col r a
      (z.2.2.restrictScalars ℚ) U modulus hmodulus (canonicalFrame U hu₁) hu₁ z.2.1 (P z.1 l k) y
  obtain ⟨c,rp,pc,pr,ph,hv,hg,hr,reg⟩ :=
    dim.2 hlocal (price := price) (tol := tol) family
      (fun z => gridTensor row col r U f a (some z.2.1)) radius hb (fun z => ht z.2.1)
      (fun z => hreg z.1 z.1.property z.2.1 z.2.2)
  exact ⟨c,rp,pc,pr,ph,hv,hg,hr,fun y hy v hv j φ => reg (⟨v,hv⟩,j,φ) (y j) (hy j)⟩
end Q484.TraceNext

