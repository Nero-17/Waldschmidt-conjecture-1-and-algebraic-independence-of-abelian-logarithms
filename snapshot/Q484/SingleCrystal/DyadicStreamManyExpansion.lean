import Q484.SingleCrystal.DyadicStreamPureExpansion
import Q484.SingleCrystal.DyadicStreamManyDirection
namespace Q484.SingleCrystal
open Q484.HeightGrid Q484.General Q484.Local Q484.Upper Q484.Smooth Q484.Compression Q484.Tensor Q484.Readout
open Q484.CompareFull Q484.Corners Q484.TraceNext Q484.Crystal Q484.Criterion Q484.Spectral Q484.Mixed Q484.MovingCompare
open NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.Arch

open Q484.JointCrystal Q484.CrystalFull
theorem streamManyExpansion {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (π : Equiv.Perm G)
    (poly : BoundedFrequency d m → G → (Fin d → ℕ) → MvPolynomial Vars K)
    {Axes : Type} (h : Fin d ≃ Letter Axes)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    {slots : ℕ} {I : Type} (idx : Fin slots ≃ Fin k × β × Fin d)
    (pick : I → Fin k → β × Fin d) (t₀ : I) (y : Vars → K)
    (slot : I → Fin k ↪ Fin slots)
    (W : ↥(allSelections (Fin k) (β × Fin d)) →
      ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β) → K)
    (τ : K →+* ℂ)
    (hW : ∀ i j, τ (W i j) = expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates k (manyDirection Axes ℂ ∘ h))) i j) :
    let w := fun i => (C (pureCoordinates k (manyDirection Axes K ∘ h) i) : MvPolynomial Vars K)
    let op := fun u => waveShear (productPerm d J₀ π) (productJet J₀ (poly u))
    let base := fun a => (modelReplacement P full m J J₀ (fun _ => op) w χ ζ q a).map (eval y)
    let coeff := fun z : (I × RawDigit k) × (Fin k × β) =>
      Sum.elim (fun f => if z.2.2 = (pick z.1.1 z.2.1).1 then
        fun x j => eval y (poly (activeFrequency (m:=m) idx (pick z.1.1) f z.2) (π x) j)
        else fun (_ : G) i => if i = 0 then (1:K) else 0)
        (fun _ => fun (_ : G) i => if i = 0 then (1:K) else 0) z.1.2
    (fun l => ((rawExpansion (m:=m) idx pick t₀ l).map base).prod) =
      letterBlocks P full m J J₀ (towerLetter slot) towerSign
        (fun z => productJet J₀ (coeff z)) W χ ζ q := by
  exact streamPureExpansion P full m J J₀ π poly
    (fun i => C (pureCoordinates k (manyDirection Axes K ∘ h) i)) χ ζ q idx pick t₀ y slot W τ
    (pureCoordinates k (manyDirection Axes ℂ ∘ h)) (streamManyDirection h τ y) hW

#print axioms streamManyExpansion
end Q484.SingleCrystal
