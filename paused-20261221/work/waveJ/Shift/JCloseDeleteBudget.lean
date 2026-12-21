import JVShiftKernel
namespace JTShiftGeom
theorem reordered_torsion_rows {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Y]
    (e : X ≃ Y × Z) (σ : Equiv.Perm X) (b : Finset Y)
    {R C : ℕ} (hb : b.card * R ^ 30 ≤ C * Fintype.card Y) :
    let bad := Finset.univ.filter fun x => (e (σ x)).1 ∈ b
    let keep := Finset.univ.filter fun x => (e (σ x)).1 ∉ b
    bad.card = (Finset.univ.filter fun x => (e x).1 ∈ b).card ∧
    keep.card = Fintype.card X - b.card * Fintype.card Z ∧
    bad.card * R ^ 30 ≤ C * Fintype.card X := by
  classical
  intro bad keep
  have hc : bad.card = b.card * Fintype.card Z := fiber_card (σ.trans e) b
  have hkeep : keep = Finset.univ \ bad := by
    ext x
    simp [keep,bad]
  refine ⟨hc.trans (fiber_card e b).symm, ?_, ?_⟩
  · rw [hkeep, Finset.card_sdiff_of_subset (Finset.subset_univ bad), Finset.card_univ, hc]
  · rw [hc, Fintype.card_congr e, Fintype.card_prod]
    calc
      _ = (b.card * R ^ 30) * Fintype.card Z := by ring
      _ ≤ (C * Fintype.card Y) * Fintype.card Z := Nat.mul_le_mul_right _ hb
      _ = _ := by ring
end JTShiftGeom
