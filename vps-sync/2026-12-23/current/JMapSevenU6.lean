import JMapSevenU6Check
import Q484.Unnumbered.DimTwoSaturationN6

namespace Q484.Unnumbered.DimTwo

/-- The product bound and failure of a square bound at one level. -/
theorem U6 (j b k : ℕ) (hj : 7 ≤ j) (hb : 4 ≤ b) (hk : 2 ≤ k) :
    let D : ℕ := 2^j
    let M : ℕ := 3^(j^2)
    let N := (D*M)^k
    let H := ⌊((2:ℝ)^j) ^ ((2:ℝ)/3)⌋₊
    NeZero N ∧ Nat.Coprime 5 N ∧
    (∀ x : Fin b → ℤ, (∃ u v : ℚ, ∀ i : Fin b, (x i : ℚ) =
      if i.val = 0 then u else if i.val = 1 then H*u else if i.val = 2 then v else 0) ↔
      ∃! z : ℤ × ℤ, integralColumns b H z = x) ∧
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
      ∀ {ι : Type} [Fintype ι] (v : Module.Basis ι ℤ (ℤ × ℤ)) (B : ι → ℝ),
        (∀ i l, ((integralColumns b H (v i) l).natAbs : ℝ) ≤ B i) →
        ∃ i, H ≤ (integralColumns b H (v i) ⟨1, by omega⟩).natAbs ∧
          (((congruences hb hd hm).ker ⊔ (columns b N H).range).index : ℝ) < (B i)^2 := by
  intro D M N H
  obtain ⟨_,hn,hp,h₁,e₁,h₂,e₂,red,_⟩ := dimTwoActual23 j b k hj hb hk
  obtain ⟨hd,hm,idx,join,budget,_⟩ := U6Check j b k hj hb hk
  refine ⟨hn,hp,saturated_columns hb H,h₁,e₁,h₂,e₂,red,hd,hm,idx,join,budget,?_⟩
  intro ι _ v B hB
  obtain ⟨i,hi⟩ := any_basis hb H v
  refine ⟨i,hi,?_⟩
  rw [join]
  have h : (D : ℝ) < (H : ℝ)^2 := by
    simpa only [D,H,Nat.cast_pow,Nat.cast_ofNat] using (level_budget j b k hj hb hk).2
  exact h.trans_le (pow_le_pow_left₀ (Nat.cast_nonneg H)
    ((Nat.cast_le.mpr hi).trans (hB i ⟨1, by omega⟩)) 2)

#print axioms U6
end Q484.Unnumbered.DimTwo
