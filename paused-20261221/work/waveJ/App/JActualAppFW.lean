import JU27Joint

namespace Q484.U27Actual
open Filter Asymptotics Q484.Tensor Q484.Stopping Q484.Unnumbered20

theorem fw_excluded_of_frequent_obstruction {κ : Type} [Fintype κ] [DecidableEq κ]
    {ι : Type*} {l : Filter ι} {m : ι → ℕ} {z H : ι → ℤ}
    (p : ∀ i, SmallNode κ (m i) (z i) (H i)) (ε : ℝ) (hε : 0 < ε)
    (hbad : ∃ᶠ i in l, ∃ e : ℕ, e ≤ 9 ∧
      ((m i : ℝ)^ε < ((p i).B : ℝ)^e ∨
        (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ) < ((p i).B : ℝ)^e ∨
        ¬ Nonempty (EqualSideTest κ (m i) (z i) (H i)))) :
    ¬ ∃ D : ι → ℝ, (∀ᶠ i in l, 1 < D i) ∧
      (∀ᶠ i in l, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ)) ∧
      (fun i => Real.log ((p i).B : ℝ)) =o[l] (fun i => Real.log (D i)) := by
  rintro ⟨D, hD, hd, hB⟩
  apply hbad
  filter_upwards [smallBasis_sameNode p hD hd hB ε hε] with i hi
  rintro ⟨e, he, h | h | h⟩
  · exact (hi.1 e he).2.1.not_gt h
  · exact (hi.1 e he).2.2.not_gt h
  · exact h hi.2

end Q484.U27Actual
