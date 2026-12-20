import Mathlib

namespace Q484.Crystal

theorem exceptionNeroPadBalance (h k e b d : ℕ) (he : e = 0 ∨ e = 2)
    (total : 4*h + 4*k + e + 2*b = 4*d) (i : Fin 4) :
    ∃ tag : Fin b → Fin 4,
      2*(h+k) + (if i.val < 2 then e else 0) +
        2*(Finset.univ.filter (fun j => (tag j).val < 2)).card = 2*d := by
  let n := d - (h+k) - (if i.val < 2 then e else 0)/2
  have hn : n ≤ b := by unfold n; split <;> omega
  let f : Fin n ↪ Fin b := ⟨Fin.castLE hn, fun _ _ H => Fin.ext (congrArg (fun z : Fin b => z.val) H)⟩
  let s := Finset.univ.map f
  have hs : s.card = n := by simp [s]
  refine ⟨fun j => if j ∈ s then 0 else 2, ?_⟩
  have eq : (Finset.univ.filter (fun j : Fin b =>
      (if j ∈ s then (0 : Fin 4) else 2).val < 2)) = s := by
    ext j
    by_cases hj : j ∈ s <;> simp [hj]
  rw [eq, hs]
  unfold n
  split <;> omega

#print axioms exceptionNeroPadBalance
end Q484.Crystal

