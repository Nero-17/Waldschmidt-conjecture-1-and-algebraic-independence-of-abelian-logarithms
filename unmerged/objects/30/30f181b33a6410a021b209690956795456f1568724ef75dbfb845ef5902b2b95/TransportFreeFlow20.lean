import Mathlib
namespace Q484.CrystalFull
noncomputable section
variable {U S : Type*} [CommRing U] [CommRing S] [Algebra U S] {I : Ideal U}

structure FreePDFlow (U S : Type*) [CommRing U] [CommRing S] [Algebra U S] where
  ε : S →ₐ[U] U
  δ : Derivation U S S
  primitive : ∀ (c : U) (z : S), ∃! y, ε y = c ∧ δ y = z

namespace FreePDFlow
variable (F : FreePDFlow U S) (d : DividedPowers I)

theorem ext_value {x y : S} (h : F.ε x = F.ε y) (k : F.δ x = F.δ y) : x = y :=
  (F.primitive (F.ε y) (F.δ y)).unique ⟨h,k⟩ ⟨rfl,rfl⟩

def γ : ℕ → S → S
  | 0, _ => 1
  | n+1, x => (F.primitive (d.dpow (n+1) (F.ε x)) (γ n x * F.δ x)).exists.choose

@[simp] theorem γ_zero (x : S) : F.γ d 0 x = 1 := rfl

theorem γ_deriv (n : ℕ) (x : S) : F.δ (F.γ d (n+1) x) = F.γ d n x * F.δ x :=
  (F.primitive (d.dpow (n+1) (F.ε x)) (F.γ d n x * F.δ x)).exists.choose_spec.2

theorem γ_const {x : S} (hx : F.ε x ∈ I) (n : ℕ) :
    F.ε (F.γ d n x) = d.dpow n (F.ε x) := by
  cases n with
  | zero => rw [γ_zero,map_one,d.dpow_zero hx]
  | succ n =>
    exact (F.primitive (d.dpow (n+1) (F.ε x)) (F.γ d n x * F.δ x)).exists.choose_spec.1

theorem γ_one {x : S} (hx : F.ε x ∈ I) : F.γ d 1 x = x := by
  apply F.ext_value
  · rw [F.γ_const d hx,d.dpow_one hx]
  · rw [F.γ_deriv d 0,γ_zero,one_mul]

theorem γ_mem {x : S} (hx : F.ε x ∈ I) {n : ℕ} (hn : n ≠ 0) :
    F.ε (F.γ d n x) ∈ I := by
  rw [F.γ_const d hx]
  exact d.dpow_mem hn hx
#print axioms γ_one
#print axioms γ_mem
end FreePDFlow
end
end Q484.CrystalFull
