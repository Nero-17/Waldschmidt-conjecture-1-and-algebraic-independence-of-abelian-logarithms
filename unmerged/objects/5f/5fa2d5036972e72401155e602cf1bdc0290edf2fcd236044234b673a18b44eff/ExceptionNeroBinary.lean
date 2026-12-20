import Q484.Crystal.ExceptionNeroBinaryPower
import Q484.Crystal.ExceptionNeroSwap

namespace Q484.Crystal

variable {I K V : Type} [Fintype I] [DecidableEq I] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]

omit [CharZero K] in theorem exceptionNeroWeightDiff (S : Submodule K V) (x : (I → Fin 2) → V)
    (hs : ∀ p i j, x (p ∘ Equiv.swap i j) - x p ∈ S)
    (p q : I → Fin 2) (he : neroBinaryWeight q = neroBinaryWeight p) :
    x q - x p ∈ S := by
  refine exceptionNeroSwap (fun z => x z - x p ∈ S) ?_ p q he.symm ?_
  · intro z hz i j
    simpa only [sub_add_sub_cancel] using S.add_mem (hs z i j) hz
  · simp

/-- In the quotient by alternating pairs, equal-weight words have equal
classes. Pure powers recover each word, including both extreme weights. -/
theorem exceptionNeroReverse (S : Submodule K V) (x : (I → Fin 2) → V)
    (hs : ∀ p i j, x (p ∘ Equiv.swap i j) - x p ∈ S)
    (h : ∀ z : K, (∑ p : I → Fin 2, z ^ neroBinaryWeight p • x p) ∈ S)
    (p : I → Fin 2) : x p ∈ S := by
  let s := Finset.univ.filter (fun q : I → Fin 2 => neroBinaryWeight q = neroBinaryWeight p)
  have pos : 0 < s.card := Finset.card_pos.mpr ⟨p, by simp [s]⟩
  have ha : ∑ q ∈ s, (x q - x p) ∈ S :=
    S.sum_mem fun q hq => exceptionNeroWeightDiff S x hs p q (Finset.mem_filter.mp hq).2
  rw [Finset.sum_sub_distrib, Finset.sum_const] at ha
  have hb : ∑ q ∈ s, x q ∈ S := exceptionNeroBinaryPower S x h p
  have hc := S.sub_mem hb ha
  rw [sub_sub_cancel, ← Nat.cast_smul_eq_nsmul K] at hc
  have hn : (s.card : K) ≠ 0 := by exact_mod_cast pos.ne'
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using S.smul_mem (s.card:K)⁻¹ hc

/-- A zero diagonal eliminates the common class in every weight fibre. -/
theorem exceptionNeroForward (S : Submodule K V) (x : (I → Fin 2) → V)
    (hs : ∀ p i j, x (p ∘ Equiv.swap i j) - x p ∈ S)
    (c : (I → Fin 2) → K)
    (h : ∀ z : K, (∑ p : I → Fin 2, z ^ neroBinaryWeight p * c p) = 0) :
    (∑ p, c p • x p) ∈ S := by
  let w := @neroBinaryWeight I _
  let W := Finset.univ.image w
  have fibre (k : ℕ) (hk : k ∈ W) :
      ∑ q ∈ Finset.univ.filter (fun q => w q = k), c q • x q ∈ S := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hk
    have hz : (∑ q ∈ Finset.univ.filter (fun q => w q = w p), c q) = 0 :=
      (Submodule.mem_bot K).mp (exceptionNeroBinaryPower (⊥ : Submodule K K) c
        (fun z => (Submodule.mem_bot K).mpr (h z)) p)
    have hd : ∑ q ∈ Finset.univ.filter (fun q => w q = w p), c q • (x q - x p) ∈ S :=
      S.sum_mem fun q hq => S.smul_mem _ (exceptionNeroWeightDiff S x hs p q
        (Finset.mem_filter.mp hq).2)
    simpa only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hz,
      zero_smul, sub_zero] using hd
  have hf := S.sum_mem fibre
  simp only [Finset.sum_filter] at hf
  rw [Finset.sum_comm] at hf
  have mem (q : I → Fin 2) : w q ∈ W := Finset.mem_image_of_mem w (Finset.mem_univ q)
  simpa [mem] using hf

#print axioms exceptionNeroForward
#print axioms exceptionNeroReverse
end Q484.Crystal

