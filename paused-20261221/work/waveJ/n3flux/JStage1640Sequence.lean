import JStage1625Finite
namespace Q484.OnePlaceFull
open Q484.TraceNext
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.OneEquation Q484.Moving25
theorem fixedLettersStrictStages1640 (B : Type) [Field B] [NumberField B] [Algebra B ℂ]
    (imag : B) (himag : imag^2 = -1) {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E : ℝ) (hE : 0 ≤ E)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25) :
    ∃ accuracy : ℝ, 0 < accuracy ∧
    ∀ (u : ℕ) (stage : ℕ → Fin u), ∃ r : Fin u, (∃ᶠ j in atTop, stage j = r) ∧
    ∀ (I : Type) [Finite I] (power vcount : I → ℕ) (η₀ K₀ C₀ b cGrid : I → ℝ),
    (∀ i, 0 < η₀ i) → (∀ i, 0 ≤ C₀ i) → (∀ i, b i + 2 ≤ cGrid i) →
    ∀ bad : ℕ → Finset ℕ, ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (M ∘ j) atTop atTop ∧
      ∀ n, stage (j n) = r ∧ M (j n) ∉ bad n ∧ n < M (j n) ∧ ∀ i,
      let z := 10 * (((2*(k+65):ℕ):ℝ) + 5)
      fixedLettersExcluded B M D k (exponent d k) p e C E accuracy d
        (k * (3 * 2^k)) (power i) (η₀ i) (2*(2*(z+1)+1)) z (K₀ i) (C₀ i)
        (fun j => (gridZ (M j))⁻¹) (vcount i) (b i) (cGrid i) (j n) := by
  obtain ⟨accuracy,ha,run⟩ := fixedLettersStageOutsideFinite B imag himag hm hd hr hl
    hk hdim p e C E hE extension comparison boundary plane
  refine ⟨accuracy,ha,?_⟩
  intro u stage
  obtain ⟨r,hr',pick⟩ := run u stage
  refine ⟨r,hr',?_⟩
  intro I inst power vcount η₀ K₀ C₀ b cGrid hη hC hc bad
  have h := pick I power vcount η₀ K₀ C₀ b cGrid hη hC hc
  choose select hs using fun n q : ℕ => h (bad n ∪ Finset.range (n+1)) q
  let j : ℕ → ℕ := Nat.rec (select 0 0) (fun n prev => select (n+1) (prev+1))
  have strict : StrictMono j := strictMono_nat_of_lt_succ
    (fun n => (hs (n+1) (j n+1)).1)
  refine ⟨j,strict,hm.comp strict.tendsto_atTop,?_⟩
  intro n
  let q := Nat.casesOn (motive := fun _ => ℕ) n 0 (fun k => j k + 1)
  have hj : j n = select n q := by cases n <;> rfl
  rw [hj]
  obtain ⟨_,hsame,hout,hex⟩ := hs n q
  refine ⟨hsame,fun hm' => hout (Finset.mem_union.mpr (Or.inl hm')),?_,hex⟩
  by_contra hsmall
  exact hout (Finset.mem_union.mpr (Or.inr (Finset.mem_range.mpr (by omega))))
end Q484.OnePlaceFull
