import Q484.Unnumbered.DimTwoBudgetN6
import Q484.Unnumbered.DimTwoIndexN6

namespace Q484.Unnumbered.DimTwo

def integralColumns (b H : ℕ) (z : ℤ × ℤ) (i : Fin b) : ℤ :=
  if i.val = 0 then z.1 else if i.val = 1 then H * z.1
  else if i.val = 2 then z.2 else 0

theorem recover {b : ℕ} (hb : 4 ≤ b) (H : ℕ) (z : ℤ × ℤ) :
    (integralColumns b H z ⟨0, by omega⟩, integralColumns b H z ⟨2, by omega⟩) = z := by
  simp [integralColumns]

theorem reduce_columns (b N H : ℕ) [NeZero N] :
    Set.range (fun z : ℤ × ℤ => fun i => (integralColumns b H z i : ZMod N)) =
      ((columns b N H).range : Set (Fin b → ZMod N)) := by
  have h (z : ℤ × ℤ) :
      (fun i => (integralColumns b H z i : ZMod N)) =
        columns b N H ((z.1 : ZMod N), (z.2 : ZMod N)) := by
    funext i
    simp [integralColumns, columns, apply_ite (Int.cast : ℤ → ZMod N)]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, (h z).symm⟩
  · rintro ⟨⟨u,v⟩, rfl⟩
    refine ⟨(u.val,v.val), ?_⟩
    simpa [ZMod.natCast_zmod_val] using h ((u.val : ℤ),(v.val : ℤ))

theorem any_basis {b : ℕ} (hb : 4 ≤ b) (H : ℕ) {ι : Type*} [Fintype ι]
    (v : Module.Basis ι ℤ (ℤ × ℤ)) :
    ∃ i, H ≤ (integralColumns b H (v i) ⟨1, by omega⟩).natAbs := by
  classical
  refine spanning_lower_bound hb H (fun i => integralColumns b H (v i))
    (fun i => by simp [integralColumns]) (v.repr (1,0)) ?_
  have hs := congrArg Prod.fst (v.sum_repr (1,0))
  simpa [integralColumns, Prod.fst_sum, zsmul_eq_mul] using hs

theorem sizes {b : ℕ} (hb : 4 ≤ b) (H : ℕ) (hh : 1 ≤ H) :
    (∀ i, (integralColumns b H (1,0) i).natAbs ≤ H) ∧
    (integralColumns b H (1,0) ⟨1, by omega⟩).natAbs = H ∧
    (∀ i, (integralColumns b H (0,1) i).natAbs ≤ 1) ∧
    (integralColumns b H (0,1) ⟨2, by omega⟩).natAbs = 1 := by
  refine ⟨?_, by simp [integralColumns], ?_, by simp [integralColumns]⟩
  · intro i
    unfold integralColumns
    split_ifs <;> simp [hh]
  · intro i
    unfold integralColumns
    split_ifs <;> simp

theorem paper_levels (j b k : ℕ) (hj : 7 ≤ j) (hb : 4 ≤ b) (hk : 2 ≤ k) :
    let D : ℕ := 2^j
    let M : ℕ := 3^(j^2)
    let N := (D*M)^k
    let H := ⌊((2:ℝ)^j) ^ ((2:ℝ)/3)⌋₊
    ∃ (hd : D ∣ N) (hm : M ∣ N),
      (congruences hb hd hm).ker.index = D * M ∧
      ((congruences hb hd hm).ker ⊔ (columns b N H).range).index = D ∧
      (D:ℝ) ^ ((1:ℝ)/4 + 2 * (1 / (100 * (b:ℝ) * k)) * k * 2) * H ≤ (D:ℝ) ∧
      ∀ {ι : Type} [Fintype ι] (v : Module.Basis ι ℤ (ℤ × ℤ)),
        ∃ i, (D:ℝ) < ((integralColumns b H (v i) ⟨1, by omega⟩).natAbs : ℝ)^2 := by
  intro D M N H
  have hm0 : D*M ∣ N := dvd_pow_self _ (by omega : k ≠ 0)
  have hd : D ∣ N := dvd_trans (dvd_mul_right D M) hm0
  have hm : M ∣ N := dvd_trans (dvd_mul_left M D) hm0
  haveI : NeZero D := ⟨by unfold D; positivity⟩
  haveI : NeZero M := ⟨by unfold M; positivity⟩
  have hi := indices hb hd hm (H : ℤ)
  have hbudget := level_budget j b k hj hb hk
  refine ⟨hd, hm, hi.1, hi.2, ?_, ?_⟩
  · simpa only [D, H, Nat.cast_pow, Nat.cast_ofNat] using hbudget.1
  · intro ι _ v
    obtain ⟨i, hi'⟩ := any_basis hb H v
    refine ⟨i, lt_of_lt_of_le ?_ (pow_le_pow_left₀ (Nat.cast_nonneg H)
      (Nat.cast_le.mpr hi') 2)⟩
    simpa only [D, H, Nat.cast_pow, Nat.cast_ofNat] using hbudget.2

#print axioms paper_levels
#print axioms reduce_columns
#print axioms sizes
end Q484.Unnumbered.DimTwo
