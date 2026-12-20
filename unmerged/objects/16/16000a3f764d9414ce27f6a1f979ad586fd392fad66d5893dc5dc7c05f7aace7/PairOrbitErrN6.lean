import Q484.SingleCrystal.PairArchRowsN6

namespace Q484.JointCrystal
open Q484.MovingCompare

theorem pairOrbitErrN6 {X K : Type} [Fintype X] [DecidableEq X] [Field K]
    (ψ : K →+* ℂ) (raw : Matrix X X K) (ideal : Matrix X X ℂ)
    (p q : Equiv.Perm X) (moved : Matrix X X K) (U₀ : Matrix X X ℂ)
    (hm : ∀ i j, moved i j = raw (p i) (q j))
    (hu : ∀ i j, U₀ i j = ideal (p i) (q j))
    {err : ℕ} {α b₁ : ℝ} (ha : 0 ≤ α)
    (bad : Finset X) (hc : bad.card ≤ err)
    (bound : ∀ i, i ∉ bad → ∀ j, ‖ψ (raw i j) - ideal i j‖ ≤ α)
    (size : ∀ i j, ‖ideal i j‖ ≤ b₁) :
    ∃ L E' : Matrix X X ℂ,
      moved.map ψ = U₀ + L + E' ∧ L.rank ≤ err ∧
      (∀ a b, ‖U₀ a b‖ ≤ b₁) ∧ ∀ a b, ‖E' a b‖ ≤ α := by
  classical
  let rows := bad.map p.symm.toEmbedding
  have hrows : rows.card ≤ err := by simpa [rows] using hc
  have hh (i : X) (hi : i ∉ rows) (j : X) : ‖ψ (moved i j) - U₀ i j‖ ≤ α := by
    rw [hm,hu]
    apply bound
    intro h
    exact hi (Finset.mem_map.mpr ⟨p i,h,p.symm_apply_apply i⟩)
  have split := (pairArchRowsN6 ψ (fun _ : Unit => moved)
    (fun _ _ : Unit => U₀) 1 err 0 1 α zero_le_one ha
    (fun _ _ => rows) (fun _ _ => hrows) (fun _ _ => hh)
    ∅ (fun _ _ _ => rfl) (by simp)).1 () ()
  obtain ⟨L,E',e,r,s⟩ := split
  exact ⟨L,E',e,r,fun i j => by rw [hu]; exact size _ _,s⟩

#print axioms pairOrbitErrN6
end Q484.JointCrystal
