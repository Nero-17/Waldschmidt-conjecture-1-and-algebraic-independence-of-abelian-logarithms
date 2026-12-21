import Q484.SingleCrystal.TrivialResidues

namespace Q484.SingleCrystal
open Q484.Criterion Q484.JointCrystal Q484.Spectral
set_option maxHeartbeats 1200000

theorem arithmeticVacuous {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Submodule ℂ E} {Φ : E →L[ℂ] ℂ} {Z : I → E} {m : ℕ}
    (receiving : Prop) (hm : 0 < m)
    (h : ¬ (W ⊓ LinearMap.ker Φ.toLinearMap < W ∧
      ∃ y : I → E, (∀ i, y i ∈ W) ∧ (∀ i, Φ (y i) = 0) ∧
        (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹))) :
    Nonempty (Arithmetic W Φ Z m receiving) := by
  obtain ⟨R, frac, B, hB⟩ := trivialResidues receiving (8*m)
  have hd : dyadicTrunc {0} (fun _ => 1) m = 1 := by
    unfold dyadicTrunc
    rw [Finset.filter_true_of_mem (by intro i hi; simp at hi; omega)]
    simp
  exact ⟨{
    F := ℚ
    J := Unit
    A := Unit
    Y := fun _ => 1
    j := ()
    hj := rfl
    hy := by simp [frob]
    q := 8*m
    hm := by exact_mod_cast hm
    hq := by omega
    R := R
    frac := frac
    localInput := B
    support := fun _ => {0}
    digits := fun _ _ => 1
    P := fun _ => 8
    diam := 0
    delta := 0
    cmp := by
      apply twoErrorAt_of_ATG
      · intros
        norm_num
      · intros
        simp
    s := Finset.univ
    cost := fun _ => 1
    u := fun _ => 1
    len := fun _ => 3
    C := 1
    H := 0
    γ := 1
    ε := 0
    scale := 1
    data := 0
    ideal := 2
    δ := 0
    hstep := by simp
    hu := by simp
    hlen := by norm_num
    hγ := by norm_num
    hdim := by norm_num
    hgap := by norm_num
    hideal := by norm_num
    hslack := by norm_num
    t := 4
    overhead := 0
    tol := 0
    Dhalf := 8
    ht := by norm_num
    hD := by norm_num
    hq' := by push_cast; exact le_of_eq (mul_comm _ _)
    hY := by norm_num
    models := fun hlt y hy hk he => (h ⟨hlt, y, hy, hk, he⟩).elim
    herr := by simp [frob, hB, hd]
    htol := by norm_num
    hsmall := by norm_num
    size := by norm_num
    small := by norm_num
    budget := by norm_num
  }⟩

end Q484.SingleCrystal
