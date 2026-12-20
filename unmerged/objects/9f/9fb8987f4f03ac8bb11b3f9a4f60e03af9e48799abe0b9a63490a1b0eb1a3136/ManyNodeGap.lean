import Q484.Compression.SeparatedGrid
import Q484.Compression.GridBoundary
noncomputable section
namespace Q484.JointCrystal
open Q484.Compression
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N d m : ℕ} [NeZero N]
  (H : AddSubgroup (ι → ZMod N)) [Fintype H]
  (q : ι → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
  (hsize : Nat.card (ι → ZMod N) = N ^ Fintype.card ι)
  (hm : m * Nat.card H = d * N ^ Fintype.card ι)

include hq hsize hm in
set_option maxHeartbeats 1800000 in
theorem manyNodeGap
    (a : ι) (u : (ι → ℤ) →+ ℂ) (M : ℕ)
    (hw : ∀ i, (if i = a then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ M)
    (η : ℝ) (hη : 0 < η) :
    let s := gridFrequencySet N d q a
    let err := fun x : ι → ℤ => (s.card : ℝ)^2 * η *
      (2 * (M : ℝ) + 1)^Fintype.card ι * ∑ i, ‖(x i : ℂ)‖
    ∃ z : (ι → ℤ) →+ ℂ, (∀ x, ‖z x - u x‖ ≤ err x) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → η / 3 ≤ ‖z x - z y‖) ∧
    ∀ R : ℝ, 1 ≤ R → (∀ x ∈ s, ‖u x‖ + err x ≤ R) →
    (∀ φ : AddChar H ℂ, ∀ k : Fin m,
      ‖z (frequency (fun i => N * q i) (fun r i => (N : ℤ) * distinctTileBase q a r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,k)).val)‖ ≤ R) ∧
    (∀ φ : AddChar H ℂ, ∀ i j : Fin m, i ≠ j →
      η / 3 ≤ ‖z (frequency (fun i => N * q i) (fun r i => (N : ℤ) * distinctTileBase q a r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,j)).val) -
        z (frequency (fun i => N * q i) (fun r i => (N : ℤ) * distinctTileBase q a r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,i)).val)‖) := by
  intro s err
  have hs : ∀ x ∈ s, ∀ i, |x i| ≤ (M : ℤ) := by
    intro x hx i
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    have hh := (distinctFrequency_bound N q a j i).le.trans (hw i)
    rw [← Int.natCast_natAbs]
    exact_mod_cast hh
  obtain ⟨z, sep, he⟩ := perturb_direction s u M hη hs
  refine ⟨z, he, sep, ?_⟩
  intro R hR hu
  let e := tileGrouping H q hq (finDualGrid ι N) hsize hm
  let f := fun y => distinctFrequency N q a (e y).val
  have hf (y) : f y ∈ s := Finset.mem_image.mpr ⟨(e y).val, Finset.mem_univ _, rfl⟩
  have inj : Function.Injective f :=
    (distinctFrequency_injective N q a).comp (Subtype.val_injective.comp e.injective)
  constructor
  · intro φ k
    let x := f (φ,k)
    change ‖z x‖ ≤ R
    calc
      ‖z x‖ ≤ ‖u x‖ + ‖z x - u x‖ := by
        simpa only [sub_add_cancel] using
          (norm_add_le (z x - u x) (u x)).trans_eq (add_comm _ _)
      _ ≤ R := (add_le_add (le_refl _) (he x)).trans (hu x (hf _))
  · intro φ i j hij
    exact sep _ (hf (φ,j)) _ (hf (φ,i)) (fun h => hij (congrArg Prod.snd (inj h)).symm)

end Q484.JointCrystal

