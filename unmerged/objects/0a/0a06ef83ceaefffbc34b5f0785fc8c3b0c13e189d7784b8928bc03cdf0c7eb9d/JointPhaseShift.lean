import Q484.JointCrystal.CurveBoxPhase
import Q484.Smooth.GlobalShiftIdeal

namespace Q484.CrystalFull
open Q484.Smooth Q484.Arch Q484.JointCrystal Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 1400000

theorem joint_shift_columns {K G : Type} [Field K] [Fintype G] [DecidableEq G]
    {d J : ℕ} (τ : K →+* ℂ) (bad : Finset G)
    (a : G → (Fin d → ℕ) → K) (b : G → (Fin d → ℕ) → ℂ)
    {ε : ℝ} (he : 0 ≤ ε)
    (ha : ∀ g ∉ bad, ∀ i : Fin d → ℕ, (∑ j, i j) < J → ‖τ (a g i) - b g i‖ ≤ ε) :
    let e := globalJetOrder G d J
    ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (shiftedJet (jetIndices d J) e 1 a).map τ = shiftedJet (jetIndices d J) e 1 b + L + E ∧
      L.rank ≤ bad.card * (jetIndices d J).card ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  intro e
  let P := shiftedJet (jetIndices d J) e 1 b
  have hp (i j : JetIndex d J × G) : ‖P i j‖ ≤ ∑ a, ∑ b, ‖P a b‖ := by
    refine (Finset.single_le_sum (f := fun b => ‖P i b‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun a => ∑ b, ‖P a b‖)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  obtain ⟨L,E,h,hr,hE,_⟩ := letter_decomposition (jetIndices d J) e bad τ
    (shiftedJet (jetIndices d J) e 1 a) P he hp (by
        intro x hx y
        simp only [P,shiftedJet,Matrix.of_apply]
        split
        · apply ha _ hx
          exact lt_of_le_of_lt (Finset.sum_le_sum (fun l _ =>
            Nat.sub_le ((e y).2.val l) ((e x).2.val l)))
            ((mem_jetIndices d J _).mp (e y).2.property)
        · simpa using he)
  exact ⟨L,E,h,hr,hE⟩

theorem joint_shift_ideal {α β K : Type} [Field K] {d N r J : ℕ} [NeZero N]
    (τ : K →+* ℂ) (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (χ : Multiplicative (Fin d → ZMod N) → Multiplicative (Fin d → ZMod N) →* Kˣ)
    (hχ : ∀ x y, (χ x y : K) = ζ ^ (∑ i, x.toAdd i * y.toAdd i).val)
    (idx : Fin r ≃ α × β × Fin d) (b : Fin r → ℤ) (a : α × β)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    let G := Multiplicative (Fin d → ZMod N)
    let q := fun _ : α × β => fun x : G => x.toAdd
    let hq : ∀ y, Function.Bijective (q y) := fun _ => Multiplicative.toAdd.bijective
    let u := fun i => -b (idx.symm (a.1,a.2,i))
    globalShiftIdeal τ J (fun _ => χ) q hq (fun _ => M) idx b a =
      globalShiftLetter J (fun y : G => ZMod.stdAddChar (∑ i, (u i : ZMod N)*y.toAdd i))
        (M.mulVec (fun i => (u i : ℂ))) := by
  intro G q hq u
  have he : (fun y : G => τ (globalShiftChar χ (q a) (hq a)
      (fun i => -(b (idx.symm (a.1,a.2,i)) : ZMod N)) y : K)) =
      (fun y : G => ZMod.stdAddChar (∑ i, (u i : ZMod N)*y.toAdd i)) := by
    funext y
    let e := Equiv.ofBijective (q a) (hq a)
    let v := fun i => -(b (idx.symm (a.1,a.2,i)) : ZMod N)
    have hv : (e.symm v).toAdd = v := e.apply_symm_apply v
    change τ (χ (e.symm v) y : K) = _
    rw [hχ,map_pow,hζ,hv]
    have hp (n : ℕ) : ZMod.stdAddChar (1 : ZMod N) ^ n = ZMod.stdAddChar (n : ZMod N) := by
      induction n with
      | zero => simp [AddChar.map_zero_eq_one]
      | succ n ih => rw [Nat.cast_succ,AddChar.map_add_eq_mul,ih.symm,pow_succ]
    rw [hp,ZMod.natCast_zmod_val]
    simp only [u,v,Int.cast_neg]
  unfold globalShiftIdeal
  rw [he]
  simp only [u,Int.cast_neg]

end Q484.CrystalFull

