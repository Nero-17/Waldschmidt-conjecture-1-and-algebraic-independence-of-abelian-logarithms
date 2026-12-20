import Q484.JointCrystal.CurveBoxDual
import Q484.JointCrystal.PairOrbitPermN7
import Q484.JointCrystal.PairChartSupportN7
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Tensor Q484.Arch Q484.Smooth Q484.Mixed Q484.Quant Q484.CompareFull Q484.Local Q484.Readout
open scoped Classical
set_option maxHeartbeats 1800000

open Q484.JointCrystal
theorem pairBoxSupportN7 {k d m N J bad : ℕ} [NeZero N]
    {β K L : Type} [Fintype β]
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra L K]
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[L] K) (R : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (ζ : Kˣ) (κ : (ZMod N)ˣ) (hζ : g (ζ : K) = (ζ : K) ^ κ.val.val)
    (χ : (Multiplicative (Fin d → ZMod N)) → (Multiplicative (Fin d → ZMod N)) →* Kˣ) 
    (hp : ∀ b y, χ b y = ζ ^ (dotProduct b.toAdd y.toAdd).val)
    (root : (ζ : K)^N = 1)
    (V : Matrix (Fin d) (Fin d) ℂ)
    (Z : BoundedFrequency d m → Matrix (JetIndex d J × (Multiplicative (Fin d → ZMod N))) (JetIndex d J × (Multiplicative (Fin d → ZMod N))) K)
    (tr : ∀ u, (Z u).map g = (Z u).submatrix (productPerm d J (pairOrbitPermN7 Multiplicative.toAdd R)) (productPerm d J (pairOrbitPermN7 Multiplicative.toAdd R)))
    (ε : ℝ) (skipped : Finset (Multiplicative (Fin d → ZMod N)))
    (split : ∀ r u, ∃ A E : Matrix (JetIndex d J × (Multiplicative (Fin d → ZMod N))) (JetIndex d J × (Multiplicative (Fin d → ZMod N))) ℂ,
      (Z u).map τ.toRingHom = frequencyIdeal τ.toRingHom (fun _ : Fin k × β => χ)
        (fun _ => Multiplicative.toAdd) (fun _ => Multiplicative.toAdd.bijective) (fun _ => V) J r u + A + E ∧
      A.rank ≤ bad ∧ (∀ i : JetIndex d J × (Multiplicative (Fin d → ZMod N)), i.2 ∉ skipped → ∀ j, A i j = 0) ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    ∀ r u, ∃ A E : Matrix (JetIndex d J × (Multiplicative (Fin d → ZMod N))) (JetIndex d J × (Multiplicative (Fin d → ZMod N))) ℂ,
      (Z u).map (orbitEmbedding τ g).toRingHom =
        frequencyIdeal (orbitEmbedding τ g).toRingHom (fun _ : Fin k × β => χ)
          (fun _ => curveBoxDual R.val R.isUnit κ) (fun _ => curveBoxDual_bijective R.val R.isUnit κ) (fun _ => V) J r u + A + E ∧
      A.rank ≤ bad ∧ (∀ i : JetIndex d J × (Multiplicative (Fin d → ZMod N)), i.2 ∉ skipped.map (pairOrbitPermN7 Multiplicative.toAdd R).symm.toEmbedding → ∀ j, A i j = 0) ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  refine pairChartSupportN7 τ g (pairOrbitPermN7 Multiplicative.toAdd R) ζ κ hζ χ
    Multiplicative.toAdd hp (fun _ => curveBoxDual R.val R.isUnit κ)
    (fun _ => curveBoxDual_bijective R.val R.isUnit κ) ?_ V Z tr ε skipped split
  intro r b y
  have he := dualShift_pair (curveBoxTransport R.val R.isUnit) κ b.toAdd y.toAdd
  change dotProduct (curveBoxDual R.val R.isUnit κ b)
    (pairOrbitPermN7 Multiplicative.toAdd R y).toAdd = κ.val * dotProduct b.toAdd y.toAdd at he
  rw [he, ← pow_mul]
  generalize dotProduct b.toAdd y.toAdd = w
  have hw : κ.val * w = ((κ.val.val * w.val : ℕ) : ZMod N) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hw, ZMod.val_natCast]
  generalize κ.val.val * w.val = n
  symm
  calc
    (ζ : K) ^ n = (ζ : K) ^ (n % N + N * (n / N)) :=
      congrArg (fun t : ℕ => (ζ : K) ^ t) (Nat.mod_add_div n N).symm
    _ = _ := by rw [pow_add, pow_mul, root, one_pow, mul_one]

#print axioms pairBoxSupportN7
end Q484.MovingCompare
