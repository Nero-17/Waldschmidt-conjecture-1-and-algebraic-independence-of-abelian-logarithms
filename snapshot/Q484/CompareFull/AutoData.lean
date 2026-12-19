import Q484.MixedFull.ArbitraryData
namespace Q484.CompareFull
open Q484.Mixed Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2304
variable {F : Type} [Field F]
variable {k d m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "Copies" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × Copies)
local notation "A₀" => (JetIndex d (jetOrder m) × G)
local notation "I₀" => (JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))

open Q484.ChartPhysical Q484.FourierCut

def AutoData [NumberField F] {Base Vars : Type} [Field Base] [Algebra Base F]
    [Fintype Vars] (D E : ℝ) (target : Option ℝ) (power : ℕ) (K C : ℝ)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (φ : F →ₐ[ℚ] ℂ)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars Base) (x : Vars → ℤ)
    (poly : R₀ → BoundedFrequency d m → Matrix A₀ A₀ (MvPolynomial Vars F))
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (V : Fin k → Matrix (Fin d) (Fin d) ℂ) (Cell : Type) (cell : R₀ → I₀ → Cell) (L : ℕ),
    (∀ t, V t * M t = 1) ∧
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

private theorem autoData_eval {Base Vars : Type} [Field Base] [Algebra Base F]
    (x : Vars → ℤ) (f : MvPolynomial Vars Base) :
    algebraMap Base F (MvPolynomial.eval (fun a => (x a : Base)) f) =
      MvPolynomial.eval (fun a => (x a : F)) (MvPolynomial.map (algebraMap Base F) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.map_C, MvPolynomial.eval_C]
  | add f h hf hh => simp only [map_add, hf, hh]
  | mul_X f i hf => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, map_intCast, hf]

set_option backward.isDefEq.respectTransparency false in
theorem autoData_model [NumberField F] {Base Vars : Type} [Field Base] [Algebra Base F]
    [Fintype Vars] {D E : ℝ} {target : Option ℝ} {power n : ℕ} {K C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {φ : F →ₐ[ℚ] ℂ}
    {tensor : (Fin k → Fin d) → MvPolynomial Vars Base} {x : Vars → ℤ}
    {poly : R₀ → BoundedFrequency d m → Matrix A₀ A₀ (MvPolynomial Vars F)}
    {M : Fin k → Matrix (Fin d) (Fin d) ℂ}
    (data : AutoData D E target power K C g φ tensor x poly M)
    (hnode : ∀ j, ‖φ (MvPolynomial.eval (fun a => (x a : F))
      (MvPolynomial.map (algebraMap Base F) (tensor j)))‖ ≤ (m:ℝ)^n)
    (hm : 1 ≤ m) :
    ArbitraryData D E target (max power n) K C g φ tensor x poly M := by
  obtain ⟨V, Cell, cell, L, hVM, hM, hV, hl, diam, rest⟩ := data
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp := pow_le_pow_right₀ hm' (le_max_left power n)
  refine ⟨V, Cell, cell, L, hVM, ?_, fun t i j => (hM t i j).trans hp,
    fun t i j => (hV t i j).trans hp, hl, diam, rest⟩
  intro j
  rw [autoData_eval x]
  exact (hnode j).trans (pow_le_pow_right₀ hm' (le_max_right power n))

#print axioms autoData_model
end Q484.CompareFull
