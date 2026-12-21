import Q484.Unnumbered.DimTwoJoinN6

namespace Q484.Unnumbered.DimTwo

theorem dimTwoActual23 (j b k : ℕ) (hj : 7 ≤ j) (hb : 4 ≤ b) (hk : 2 ≤ k) :
    let D : ℕ := 2^j
    let M : ℕ := 3^(j^2)
    let N := (D*M)^k
    let H := ⌊((2:ℝ)^j) ^ ((2:ℝ)/3)⌋₊
    1 ≤ H ∧ NeZero N ∧ Nat.Coprime 5 N ∧
    (∀ i, (integralColumns b H (1,0) i).natAbs ≤ H) ∧
    (integralColumns b H (1,0) ⟨1, by omega⟩).natAbs = H ∧
    (∀ i, (integralColumns b H (0,1) i).natAbs ≤ 1) ∧
    (integralColumns b H (0,1) ⟨2, by omega⟩).natAbs = 1 ∧
    Set.range (fun z : ℤ × ℤ => fun i => (integralColumns b H z i : ZMod N)) =
      ((columns b N H).range : Set (Fin b → ZMod N)) ∧
    ∃ (hd : D ∣ N) (hm : M ∣ N),
      (congruences hb hd hm).ker.index = D * M ∧
      ((congruences hb hd hm).ker ⊔ (columns b N H).range).index = D ∧
      (D:ℝ) ^ ((1:ℝ)/4 + 2 * (1 / (100 * (b:ℝ) * k)) * k * 2) * H ≤ (D:ℝ) ∧
      ∀ {ι : Type} [Fintype ι] (v : Module.Basis ι ℤ (ℤ × ℤ)),
        ∃ i, (D:ℝ) < ((integralColumns b H (v i) ⟨1, by omega⟩).natAbs : ℝ)^2 := by
  intro D M N H
  have hh : 1 ≤ H := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_rpow (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by norm_num)
  haveI hn : NeZero N := ⟨by unfold N D M; positivity⟩
  have hp : Nat.Coprime 5 N := by
    exact (((by decide : Nat.Coprime 5 2).pow_right j).mul_right
      ((by decide : Nat.Coprime 5 3).pow_right (j^2))).pow_right k
  obtain ⟨u,v,w,x⟩ := sizes hb H hh
  exact ⟨hh, hn, hp, u, v, w, x, reduce_columns b N H, paper_levels j b k hj hb hk⟩

#print axioms dimTwoActual23
end Q484.Unnumbered.DimTwo
