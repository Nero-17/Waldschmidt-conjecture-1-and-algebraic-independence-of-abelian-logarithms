import Q484.MixedFull.ArbitraryNode
namespace Q484.Mixed
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2304
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F]
variable {k d m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "Copies" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × Copies)
local notation "A₀" => (JetIndex d (jetOrder m) × G)
local notation "I₀" => (JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))

open Q484.ChartPhysical Q484.FourierCut

def ArbitraryData [NumberField F] {Base Vars : Type} [Field Base] [Algebra Base F]
    [Fintype Vars] (D E : ℝ) (target : Option ℝ) (power : ℕ) (K C : ℝ)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (φ : F →ₐ[ℚ] ℂ)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars Base) (x : Vars → ℤ)
    (poly : R₀ → BoundedFrequency d m → Matrix A₀ A₀ (MvPolynomial Vars F))
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (V : Fin k → Matrix (Fin d) (Fin d) ℂ) (Cell : Type) (cell : R₀ → I₀ → Cell) (L : ℕ),
    (∀ t, V t * M t = 1) ∧
    (∀ i, ‖φ (algebraMap Base F (MvPolynomial.eval (fun j => (x j : Base)) (tensor i)))‖ ≤ (m:ℝ)^power) ∧
    (∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power) ∧
    (∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power) ∧
    (0 < L) ∧
    (∀ r x y, cell r x = cell r y → ∀ j,
      (Q484.Arch.frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val) x j -
       Q484.Arch.frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val) y j).natAbs ≤ L) ∧
    let X₀ := fun j => (x j : F)
    let left := fun (r : R₀) (u : BoundedFrequency d m) => (poly r u).map (MvPolynomial.eval X₀)
    let P := (m:ℝ)*D^(2*exponent d k)
    (L : ℝ) ≤ P*(smoothR m)^C ∧
    (∀ r u,
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (B Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, cell r x ≠ cell r y → B x y = 0) ∧
      (Z.rank : ℝ) ≤ K*((smoothR m)^30)⁻¹*Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(target.elim 2 (fun t => max (E+3) t + 4)))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(P*(smoothR m)^C))

theorem ArbitraryData.model [NumberField F] {Base Vars : Type} [Field Base] [Algebra Base F]
    [Fintype Vars] (D E : ℝ) (target : Option ℝ) (power : ℕ) (K C : ℝ)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (φ : F →ₐ[ℚ] ℂ)
    (σ : F →+* ℂ) (χ : G → G →* Fˣ)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars Base) (x : Vars → ℤ) (ζ : F)
    (poly : R₀ → BoundedFrequency d m → Matrix A₀ A₀ (MvPolynomial Vars F))
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hχ : Function.Injective χ)
    (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (data : ArbitraryData D E target power K C g φ tensor x poly M) :
    let X₀ := fun j => (x j : F)
    let h₁ := fun i => MvPolynomial.eval X₀ (MvPolynomial.map (algebraMap Base F) (tensor i))
    let left := fun r u => (poly r u).map (MvPolynomial.eval X₀)
    LocalModel D E target power K C g (weightedSampleDirection φ tensor x M)
      φ.toRingHom divisionQ (fun _ => χ) h₁ ζ left := by
  obtain ⟨V, Cell, cell, L, hVM, hh, hM, hV, hl, diam, side, boxes⟩ := data
  exact arbitrary_node (m := m) (k := k) (d := d) D E target power K C g φ σ χ tensor x ζ poly M V hχ hζ hroot hval hVM
    hh hM hV Cell cell L hl diam side boxes

#print axioms ArbitraryData.model
end Q484.Mixed
