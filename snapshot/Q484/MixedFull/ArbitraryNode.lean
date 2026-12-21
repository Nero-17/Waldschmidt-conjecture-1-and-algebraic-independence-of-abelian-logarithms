import Q484.MixedFull.ArbitraryDivision
import Q484.CompareFull.WeightedGrid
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

set_option backward.isDefEq.respectTransparency true in
open MvPolynomial hiding X in
private theorem arbitrary_spec {Base Vars : Type} [Field Base] [Algebra Base F]
    (x : Vars → ℤ) (p : MvPolynomial Vars Base) :
    MvPolynomial.eval (fun i => (x i : F)) (MvPolynomial.map (algebraMap Base F) p) =
      algebraMap Base F (MvPolynomial.eval (fun i => (x i : Base)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [map_C,eval_C]
  | add _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
  | mul_X _ i h => simp only [map_mul,map_X,eval_X,h,map_intCast]

theorem arbitrary_node [NumberField F] {Base Vars : Type} [Field Base] [Algebra Base F]
    [Fintype Vars] (D E : ℝ) (target : Option ℝ) (power : ℕ) (K C : ℝ)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (φ : F →ₐ[ℚ] ℂ)
    (σ : F →+* ℂ) (χ : G → G →* Fˣ)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars Base) (x : Vars → ℤ) (ζ : F)
    (poly : R₀ → BoundedFrequency d m → Matrix A₀ A₀ (MvPolynomial Vars F))
    (M V : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hχ : Function.Injective χ)
    (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (hVM : ∀ t, V t * M t = 1)
    (hh : ∀ i, ‖φ (algebraMap Base F (MvPolynomial.eval (fun j => (x j : Base)) (tensor i)))‖ ≤ (m:ℝ)^power)
    (hM : ∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power)
    (hV : ∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power)
    (Cell : Type) (cell : R₀ → I₀ → Cell)
    (L : ℕ) (hl : 0 < L)
    (diam : ∀ r x y, cell r x = cell r y → ∀ j,
      (Q484.Arch.frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val) x j -
       Q484.Arch.frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val) y j).natAbs ≤ L) :
    let X₀ := fun j => (x j : F)
    let h₁ := fun i => MvPolynomial.eval X₀ (MvPolynomial.map (algebraMap Base F) (tensor i))
    let left := fun (r : R₀) (u : BoundedFrequency d m) => (poly r u).map (MvPolynomial.eval X₀)
    let P := (m:ℝ)*D^(2*exponent d k)
    (L : ℝ) ≤ P*(smoothR m)^C →
    (∀ r u,
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (B Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, cell r x ≠ cell r y → B x y = 0) ∧
      (Z.rank : ℝ) ≤ K*((smoothR m)^30)⁻¹*Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(target.elim 2 (fun t => max (E+3) t + 4)))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(P*(smoothR m)^C)) →
    LocalModel D E target power K C g (weightedSampleDirection φ tensor x M)
      φ.toRingHom divisionQ (fun _ => χ) h₁ ζ left := by
  intro X₀ h₁ left P hside boxes
  have eq : (fun i => φ.toRingHom (h₁ i)) =
      (fun i => φ (algebraMap Base F (MvPolynomial.eval (fun j => (x j : Base)) (tensor i)))) :=
    funext fun i => congrArg (fun a : F => φ a) (arbitrary_spec (F := F) x (tensor i))
  exact model_of_arbitrary_division (k := k) (d := d) (m := m) D E target power K C g
    (weightedSampleDirection φ tensor x M) φ.toRingHom σ χ h₁ ζ left M V hχ hζ hroot hval hVM
    (congrArg (globalFullTransform M) eq) (fun i => (congrArg norm (congrFun eq i)).le.trans (hh i))
    hM hV Cell cell L hl diam hside boxes

#print axioms arbitrary_node
end Q484.Mixed
