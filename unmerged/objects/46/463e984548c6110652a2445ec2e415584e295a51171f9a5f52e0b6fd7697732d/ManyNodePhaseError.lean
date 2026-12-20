import Q484.Compression.PhysicalPhaseError
import Q484.Compression.AtomPhase
noncomputable section
namespace Q484.JointCrystal
open Q484.Compression Q484.Smooth
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000

theorem manyNodePhaseError {σ T X ι : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [Fintype T] [DecidableEq T]
    (full : Finset σ) (m J : ℕ)
    (C : Matrix X (RetainedBox full m J × T) ℂ)
    (R : Matrix (RetainedBox full m J × T) X ℂ)
    (scalar : T → ℂ) (proper : T → σ → ℂ)
    (u v : ↥full → ((ι → ℤ) →+ ℂ)) (δ : T → ↥full → ι → ℤ) (a b B L E : ℝ)
    (hC : ∀ i j, ‖C i j‖ ≤ a) (hR : ∀ i j, ‖R i j‖ ≤ b)
    (hB : 0 ≤ B) (hL : 1 ≤ L) (hE : 0 ≤ E)
    (hc : ∀ t, ‖Complex.exp (scalar t)‖ ≤ B)
    (hu : ∀ t j, ‖u j (δ t j)‖ + E ≤ L)
    (hp : ∀ t i, i ∉ full → ‖proper t i‖ ≤ L)
    (he : ∀ t j, ‖v j (δ t j) - u j (δ t j)‖ ≤ E)
    (x y : X) :
    let z := fun t => (scalar t, atomLinear full u (δ t) (proper t))
    let z' := fun t => (scalar t, atomLinear full v (δ t) (proper t))
    let K := J + full.card * (m-1)
    let A := fun u : T → ℂ × (σ → ℂ) => C *
      Matrix.blockDiagonal (fun t => retainedMatrix full m J (polyMul
        (phaseCoupling K (fun j => Complex.exp (u t).1 * expWeight j)
          (phaseLinear (u t).2)))) * R
    ‖A z' x y - A z x y‖ ≤
      (Fintype.card (RetainedBox full m J × T) : ℝ)^2 * a * b *
        (B * K * (max 1 ((Fintype.card σ : ℝ) * L))^K * E) := by
  intro z z'
  refine physical_phase_error full m J C R z z' a b B L E hC hR hB hL hE hc
    (fun _ => rfl) ?_ ?_ ?_ x y
  · intro t i
    simp only [z,atomLinear]
    split
    · exact (le_add_of_nonneg_right hE).trans (hu t _)
    · exact hp t i ‹_›
  · intro t i
    simp only [z',atomLinear]
    split
    · rename_i hi
      let j : ↥full := ⟨i,hi⟩
      have h := norm_sub_le (v j (δ t j)) (u j (δ t j))
      have h' := norm_add_le (v j (δ t j) - u j (δ t j)) (u j (δ t j))
      rw [sub_add_cancel] at h'
      exact h'.trans ((add_le_add_left (he t j) _).trans ((add_comm _ _).le.trans (hu t j)))
    · exact hp t i ‹_›
  · intro t i
    simp only [z,z',atomLinear]
    split
    · exact he t _
    · simpa using hE

end Q484.JointCrystal
