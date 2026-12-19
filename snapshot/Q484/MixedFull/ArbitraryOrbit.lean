import Q484.MixedFull.ArbitraryDivision
import Q484.Smooth.GlobalCosetDirection
namespace Q484.Mixed
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F]
variable {k d m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "Copies" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × Copies)
local notation "A₀" => (JetIndex d (jetOrder m) × G)
local notation "I₀" => (JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))

open Q484.ChartPhysical Q484.FourierCut

def ArbitraryOrbit (D E : ℝ) (power : ℕ) (K C : ℝ)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (φ : F →+* ℂ) (direction : Fin d → ℂ) (h₀ : (Fin k → Fin d) → F)
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F) : Prop :=
  ∃ (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (z : Fin k → Fin d → ℂ),
    (∀ i, φ (h₀ i) = ∏ a, z a (i a)) ∧
    (∀ a, (M a).transpose.mulVec (z a) = direction) ∧
  ∃ (V : Fin k → Matrix (Fin d) (Fin d) ℂ) (Cell : Type) (cell : R₀ → I₀ → Cell) (L : ℕ),
    (∀ t, V t * M t = 1) ∧
    (∀ i, ‖φ (h₀ i)‖ ≤ (m:ℝ)^power) ∧
    (∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power) ∧
    (∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power) ∧
    (0 < L) ∧
    (∀ r x y, cell r x = cell r y → ∀ j,
      (Q484.Arch.frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val) x j -
       Q484.Arch.frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val) y j).natAbs ≤ L) ∧
    let P := (m:ℝ)*D^(2*exponent d k)
    (L : ℝ) ≤ P*(smoothR m)^C ∧
    (∀ r u,
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (B Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map φ - err) * basis = B + Z ∧
      (∀ x y, cell r x ≠ cell r y → B x y = 0) ∧
      (Z.rank : ℝ) ≤ K*((smoothR m)^30)⁻¹*Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(P*(smoothR m)^C))

theorem ArbitraryOrbit.model (D E : ℝ) (power : ℕ) (K C : ℝ)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (direction : Fin d → ℂ) (τ : F →+* ℂ)
    (σ : F →+* ℂ) (χ : G → G →* Fˣ)
    (h₀ : (Fin k → Fin d) → F) (ζ : F)
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (hχ : Function.Injective χ)
    (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (data : ArbitraryOrbit D E power K C g τ direction h₀ left) :
    LocalModel D E none power K C g (fun i => ∏ a, direction (i a))
      τ divisionQ (fun _ => χ) h₀ ζ left := by
  obtain ⟨M,z,hpure,act,V,Cell,cell,L,hVM,hh,hM,hV,hl,diam,side,boxes⟩ := data
  refine model_of_arbitrary_division (m := m) (k := k) (d := d) D E none power K C g
    (fun i => ∏ a, direction (i a)) τ σ χ h₀ ζ left M V hχ hζ hroot hval hVM ?_
    hh hM hV Cell cell L hl diam side boxes
  rw [show (fun i => τ (h₀ i)) = (fun i => ∏ a, z a (i a)) from funext hpure]
  funext i
  rw [globalFullTransform_pure]
  exact Finset.prod_congr rfl fun a _ => congrFun (act a) (i a)

#print axioms ArbitraryOrbit.model
end Q484.Mixed
