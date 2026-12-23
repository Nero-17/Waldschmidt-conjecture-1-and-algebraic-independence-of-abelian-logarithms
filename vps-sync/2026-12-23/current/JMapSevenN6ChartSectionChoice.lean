import Mathlib
namespace Q484.N6SectionChoice

variable {X S : Type*}

/-- The height of the zero locus is its dimension plus one, with empty locus at zero. -/
inductive Cuts (zero : S → Set X) (height : Set X → ℕ) :
    ∀ n : ℕ, Set X → (Fin n → S) → Prop
  | empty (Z : Set X) (v : Fin 0 → S) (done : Z = ∅) : Cuts zero height 0 Z v
  | step {n : ℕ} (Z : Set X) (a : S) (v : Fin n → S)
      (drop : Z.Nonempty → height (Z ∩ zero a) < height Z)
      (rest : Cuts zero height n (Z ∩ zero a) v) :
      Cuts zero height (n+1) Z (Fin.cons a v)

theorem chooseSections (zero : S → Set X) (height : Set X → ℕ)
    (h : S) (g : ℕ) (initial : height (zero h) ≤ g) (emptyHeight : height ∅ = 0)
    (positive : ∀ Z : Set X, Z.Nonempty → 0 < height Z)
    (closed : Set X → Prop) (start : closed (zero h))
    (stable : ∀ Z, closed Z → ∀ a, closed (Z ∩ zero a))
    (avoid : ∀ Z, closed Z → Z.Nonempty → ∃ a, height (Z ∩ zero a) < height Z) :
    ∃ v : Option (Fin g) → S, v none = h ∧
      Cuts zero height g (zero h) (fun i => v (some i)) ∧
      ∀ x : X, ∃ j, x ∉ zero (v j) := by
  classical
  have build (n : ℕ) (Z : Set X) (hz : closed Z) (bound : height Z ≤ n) :
      ∃ v : Fin n → S, Cuts zero height n Z v ∧ ∀ x ∈ Z, ∃ i, x ∉ zero (v i) := by
    induction n generalizing Z with
    | zero =>
      have hempty : Z = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun x hx => (Nat.not_lt_of_ge bound) (positive Z ⟨x,hx⟩))
      exact ⟨Fin.elim0, .empty Z _ hempty, fun x hx => False.elim (by simpa [hempty] using hx)⟩
    | succ n ih =>
      obtain ⟨a,drop,next⟩ : ∃ a : S,
          (Z.Nonempty → height (Z ∩ zero a) < height Z) ∧ height (Z ∩ zero a) ≤ n := by
        by_cases hn : Z.Nonempty
        · obtain ⟨a,ha⟩ := avoid Z hz hn
          exact ⟨a,fun _ => ha,by omega⟩
        · have he := Set.not_nonempty_iff_eq_empty.mp hn
          subst Z
          have hzero := emptyHeight
          exact ⟨h,fun hne => (hn hne).elim,by simp [hzero]⟩
      obtain ⟨v,hv,cover⟩ := ih (Z ∩ zero a) (stable Z hz a) next
      refine ⟨Fin.cons a v, .step Z a v drop hv, ?_⟩
      intro x hx
      by_cases ha : x ∈ zero a
      · obtain ⟨i,hi⟩ := cover x ⟨hx,ha⟩
        exact ⟨i.succ,by simpa using hi⟩
      · exact ⟨0,by simpa using ha⟩
  obtain ⟨v,hv,cover⟩ := build g (zero h) start initial
  refine ⟨fun j => j.elim h v,rfl,hv,?_⟩
  intro x
  by_cases hx : x ∈ zero h
  · obtain ⟨i,hi⟩ := cover x hx
    exact ⟨some i,hi⟩
  · exact ⟨none,hx⟩
end Q484.N6SectionChoice
