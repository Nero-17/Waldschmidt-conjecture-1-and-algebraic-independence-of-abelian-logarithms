import Q484.Crystal.ExceptionNeroModeSpace
namespace Q484.Crystal
noncomputable section
open Finset
abbrev NeroBalanced (n : ℕ) := {u : Fin n → Fin 2 //
  (univ.filter (fun j => u j = 0)).card = (univ.filter (fun j => u j = 1)).card}

def neroModeAtom {n : ℕ} (p q : Fin 4 → ℂ × ℂ) (tag : Fin n → Fin 4)
    (u : NeroBalanced n) :=
  neroTensorRow (fun j => let a := if u.val j = 0 then p (tag j) else q (tag j); ![a.1,a.2])

theorem exceptionNeroModeExpand {D : Type} [Fintype D] [DecidableEq D]
    {N : ℕ} {m : D → ℕ} (e : (Σ a, Fin (m a)) ≃ Fin N)
    (p q : Fin 4 → ℂ × ℂ) (tag : ∀ a, Fin (m a) → Fin 4)
    (φ : ∀ a, ((Fin (m a) → Fin 2) → ℂ) →ₗ[ℂ] ℂ)
    (hφ : ∀ a, φ a ∈ neroModeSpace p q (tag a)) :
    neroBlockRow e φ ∈ Submodule.span ℂ (Set.range (fun u : ∀ a, NeroBalanced (m a) =>
      neroBlockRow e (fun a => neroModeAtom p q (tag a) (u a)))) := by
  classical
  have each (a : D) : ∃ c : NeroBalanced (m a) → ℂ,
      ∑ i, c i • neroModeAtom p q (tag a) i = φ a :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hφ a)
  choose c hc using each
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun u => ∏ a, c a (u a),?_⟩
  have elem (a : D) (r : Fin (m a) → Fin 2) :
      φ a (Pi.single r 1) = ∑ i, c a i * neroModeAtom p q (tag a) i (Pi.single r 1) := by
    rw [← hc a]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  unfold neroBlockRow
  simp only [elem, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.prod_sum (fun a i => c a i * neroModeAtom p q (tag a) i (Pi.single (r a) 1))]
  simp only [Finset.sum_smul,Finset.prod_mul_distrib]

def neroPadTag {D P : Type} {m : D → ℕ} (tag : ∀ a, Fin (m a) → Fin 4)
    (pad : P → Fin 4) : ∀ a : D ⊕ P, Fin (neroPadSize m a) → Fin 4
  | .inl a => tag a
  | .inr b => fun _ => pad b

theorem exceptionNeroModePadded {D P Ω : Type} [Fintype D] [DecidableEq D]
    [Fintype P] [DecidableEq P] [Fintype Ω] {N : ℕ} {m : D → ℕ}
    (e : (Σ a : D ⊕ P, Fin (neroPadSize m a)) ≃ Fin N)
    (w : ℂ) (tag : ∀ a, Fin (m a) → Fin 4) (pad : P → Fin 4)
    (c : Ω → ℂ) (φ : Ω → ∀ a, ((Fin (m a) → Fin 2) → ℂ) →ₗ[ℂ] ℂ) :
    let p := neroConcreteNormalize (neroConcreteP w)
    let q := neroConcreteNormalize (neroConcreteQ w)
    (∀ ω a, φ ω a ∈ neroModeSpace p q (tag a)) →
    (∑ ω, c ω • neroBlockRow e (neroPadRows w pad (φ ω))) ∈
      Submodule.span ℂ (Set.range (fun u : ∀ a : D ⊕ P, NeroBalanced (neroPadSize m a) =>
        neroBlockRow e (fun a => neroModeAtom p q (neroPadTag tag pad a) (u a)))) := by
  intro p q h
  apply Submodule.sum_mem
  intro ω _
  apply Submodule.smul_mem
  apply exceptionNeroModeExpand
  rintro (a|b)
  · exact h ω a
  · exact exceptionNeroModeDet p q (pad b)

#print axioms exceptionNeroModePadded
#print axioms exceptionNeroModeExpand
end
end Q484.Crystal


