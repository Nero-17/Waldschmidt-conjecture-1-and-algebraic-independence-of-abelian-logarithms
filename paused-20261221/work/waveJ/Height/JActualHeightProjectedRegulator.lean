import JActualHeightProjectedMatrix

namespace Q484.Height

theorem actualProjectedRegulator {p : ℕ} [Fact p.Prime]
    {I : Type} [Fintype I] [DecidableEq I]
    {L k : Type} [Field L] [Algebra ℚ_[p] L] [Field k]
    (N : Submodule ℤ_[p] (I → ℤ_[p])) (a : ℕ)
    (cover : ∀ z : I → ℤ_[p], (p : ℤ_[p]) ^ a • z ∈ N)
    (b : Module.Basis I ℤ_[p] N)
    (B : Matrix I I ℤ) (G : Matrix I I ℚ_[p])
    (approximation : ∀ i, ∃ z : I → ℤ_[p],
      (fun j => (B j i : ℤ_[p])) - (b i : I → ℤ_[p]) = (p : ℤ_[p]) ^ (a + 1) • z)
    (ρ : ℤ_[p] →+* k) (hp : ρ p = 0) :
    let D := B.map (Int.castRingHom ℚ_[p])
    let M := D.transpose * G * D
    B.det ≠ 0 ∧ (M.det = 0 ↔ G.det = 0) ∧
      ∃ (q : ℚ) (u : ℤ_[p]ˣ),
        (M.map (algebraMap ℚ_[p] L)).det =
          algebraMap ℚ_[p] L (((u : ℤ_[p]) : ℚ_[p]) * ((B.det : ℚ_[p]) ^ 2 * q)) := by
  intro D M
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hd := actualProjectedMatrix N (p : ℤ_[p]) hp0 a cover b
    (B.map (Int.castRingHom ℤ_[p])) approximation ρ hp
  have hb : B.det ≠ 0 := by
    intro e
    apply hd
    refine ((Int.castRingHom ℤ_[p]).map_det B).symm.trans ?_
    rw [e, map_zero]
  have hn : (B.det : ℚ_[p]) ^ 2 ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr hb)
  obtain ⟨eq, unit⟩ := actualIntegerRegulatorImage (L := L) B G
  refine ⟨hb, ?_, unit⟩
  rw [eq, mul_eq_zero, or_iff_right hn]

end Q484.Height
