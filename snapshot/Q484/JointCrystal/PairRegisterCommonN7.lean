import Q484.JointCrystal.PairRegisterMoveN7
namespace Q484.JointCrystal
open Q484.Upper Q484.Smooth Q484.Mixed Q484.Arch Q484.CompareFull Matrix
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

theorem pairRegisterCommonN7 {Ξ σ D κ W : Type}
    [Fintype σ] [DecidableEq σ] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {k₃ m J d₀ N n₀ : ℕ} [NeZero N] {full : Finset σ}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    {d k J₀ : ℕ} {G β K : Type}
    [Group G] [Fintype G] [DecidableEq G] [Field K] [CharZero K]
    (u : RegisterGrid Ξ (JetIndex d J₀ × G) D κ W k₃ m J d₀ N full q)
    (slot : Fin k × β → BoundedFrequency d m → Ξ)
    (τ : K →+* ℂ) (χ : Fin k × β → G → G →* Kˣ)
    (phase : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (phase a))
    (U₀ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (π : Equiv.Perm G) (label : G → Fin d → ZMod N)
    (pairing : ∀ r b g, τ (χ r b g : K) = ZMod.stdAddChar (dotProduct (phase r b) (label g)))
    (base : ∀ r v, u.U₀ (slot r v) = frequencyIdeal τ χ phase hq (fun b => U₀ b.1) J₀ r v) :
    let moved := pairRegisterMoveN7 u (productPerm d J₀ π)
    (∀ r v, moved.U₀ (slot r v) =
      globalShiftLetter J₀
        (fun g => (ZMod.stdAddChar (dotProduct (fun i => -(v.val i : ZMod N)) (label (π g))) : ℂ))
        (U₀ r.1 *ᵥ (fun i => -(v.val i : ℂ)))) ∧
    (∀ a b c v, moved.U₀ (slot (a,b) v) = moved.U₀ (slot (a,c) v)) ∧
    moved.M = u.M ∧ moved.cost = u.cost ∧ moved.bound = u.bound := by
  intro moved
  have h (r : Fin k × β) (v : BoundedFrequency d m) :=
    pairRegisterLabelN7 u (slot r v) τ χ phase hq (fun b => U₀ b.1)
      r v π label (pairing r) (base r v)
  refine ⟨h,?_,rfl,rfl,rfl⟩
  intro a b c v
  exact (h (a,b) v).trans (h (a,c) v).symm

#print axioms pairRegisterCommonN7
end Q484.JointCrystal
