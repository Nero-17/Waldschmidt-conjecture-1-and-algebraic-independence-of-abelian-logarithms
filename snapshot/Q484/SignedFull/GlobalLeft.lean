import Q484.TraceNext.LiftLocal
import Q484.TraceNext.LiftConjugate
import Q484.TraceNext.LiftInverse

namespace Q484.TraceNext
open Q484.Smooth Q484.Compression Q484.Corners
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

private theorem liftRatioNat {a b c d n : ℕ}
    (transfer : ∀ κ : ℝ, (a : ℝ) ≤ κ * b → (c : ℝ) ≤ κ * d)
    (h : n * a ≤ b) : n * c ≤ d := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have ha : (n : ℝ) * a ≤ b := by exact_mod_cast h
  have hc := transfer (n : ℝ)⁻¹ ((le_inv_mul_iff₀ hn').2 ha)
  have hd := (le_inv_mul_iff₀ hn').1 hc
  exact_mod_cast hd

variable (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
  {α β G W : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Group G] [Fintype G] [DecidableEq G] {N d J₀ R : ℕ} [NeZero N] {tol : ℝ}

local notation "Rows" => (Y × ((T × (α × β → G)) × (α × β → JetIndex d J₀)))

theorem globalLeft (eqv : W ≃ (α × β → JetIndex d J₀ × G)) (reg : α × β)
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ t, D' t * M₀ t = 1)
    (qG : α × β → G → Fin d → ZMod N)
    (χ : α × β → G → G →* ℂˣ) (hχ : ∀ r, Function.Injective (χ r))
    (mat : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ)
    (Z : Matrix Rows Rows ℂ)
    (Z₀ L E₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ)
    (hZ : Z = originalShift T Y reg Z₀)
    (split : Z₀ - simplexSampleU (RingHom.id ℂ) (χ reg) J₀ (M₀ reg.1) (qG reg) *
      mat * simplexSampleD (RingHom.id ℂ) (χ reg) J₀ (D' reg.1) (qG reg) = L + E₀)
    (rank : 2 * R^3 * L.rank ≤ Fintype.card (JetIndex d J₀ × G))
    (htol : 0 ≤ tol) (err : ∀ i j, ‖E₀ i j‖ ≤ tol) :
    let U := globalBlocksC Y (multiJointC T (fun r : α × β =>
      simplexSampleU (RingHom.id ℂ) (χ r) J₀ (M₀ r.1) (qG r)))
    let V := globalBlocksD Y (multiJointD T (fun r : α × β =>
      simplexSampleD (RingHom.id ℂ) (χ r) J₀ (D' r.1) (qG r)))
    ∃ L' E' : Matrix Rows Rows ℂ, Z - U * registerShift T
      (registerShift Y ((jointShift eqv reg mat).submatrix eqv.symm eqv.symm)) * V = L' + E' ∧
      2 * R^3 * L'.rank ≤ Fintype.card Rows ∧ ∀ i j, ‖E' i j‖ ≤ tol := by
  intro U V
  refine ⟨originalShift T Y reg L, originalShift T Y reg E₀, ?_,
    liftRatioNat (fun _ h => originalShift_rank T Y reg L h) rank,
    originalShift_bound T Y reg E₀ htol err⟩
  let u := fun r : α × β => simplexSampleU (RingHom.id ℂ) (χ r) J₀ (M₀ r.1) (qG r)
  let v := fun r : α × β => simplexSampleD (RingHom.id ℂ) (χ r) J₀ (D' r.1) (qG r)
  have hconj := liftConjugate T Y reg u v mat (fun j _ => liftInverse J₀ M₀ D' hDM qG χ hχ j)
  rw [jointShift_back, hZ]
  exact (congrArg (fun A => originalShift T Y reg Z₀ - A) hconj).trans
    ((originalShift_sub T Y reg _ _).symm.trans
      ((congrArg (originalShift T Y reg) split).trans (originalShift_add T Y reg L E₀)))

#print axioms globalLeft
end Q484.TraceNext
