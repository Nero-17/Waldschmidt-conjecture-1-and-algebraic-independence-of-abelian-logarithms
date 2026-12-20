import Q484.JointCrystal.CurveBoxChartPoints
import Q484.Readout.GridTube

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Readout Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {I J : Type} {d N : ℕ} [NeZero N] (h : Fin d ≃ Col I J)

def curveSimultaneous (v : CurveBoxBlock I → Fin 2 → ZMod N) (i : Fin d) : ZMod N :=
  match h i with
  | .log j a => v (.inl j) a
  | .moving a j => v (.inr (.inl j)) a
  | .fixed a j => v (.inr (.inr j)) a
  | _ => 0

@[simp] theorem curveSimultaneous_scalar (v : CurveBoxBlock I → Fin 2 → ZMod N) :
    curveSimultaneous h v (h.symm .scalar) = 0 := by simp [curveSimultaneous]

@[simp] theorem curveSimultaneous_pair (v : CurveBoxBlock I → Fin 2 → ZMod N)
    (b : CurveBoxBlock I) : curveBoxPair h b (curveSimultaneous h v) = v b := by
  funext a
  rcases b with i | (j|j) <;> simp [curveBoxPair,curveBoxColumn,curveSimultaneous]

def curveSampleEmbed : (CurveBoxBlock I → Fin 2 → ZMod N) ↪ (Fin d → ZMod N) where
  toFun := curveSimultaneous h
  inj' := by
    intro v w he
    funext b
    simpa using congrArg (curveBoxPair h b) he

theorem curveSamplePair (x : Fin d → ZMod N) (v : CurveBoxBlock I → Fin 2 → ZMod N)
    (b : CurveBoxBlock I) :
    curveBoxPair h b (x + curveSampleEmbed h v) = curveBoxPair h b x + v b := by
  change curveBoxPair h b x + curveBoxPair h b (curveSimultaneous h v) = _
  rw [curveSimultaneous_pair]

def curveMarkedSource (i : I) (x : Fin d → ZMod N) : FullGrid (Fin 2) N :=
  (⟨(x (h.symm .scalar)).val, ZMod.val_lt _⟩, -curveBoxPair h (.inl i) x,
    fun j => curveBoxPair h (.inr (.inl j)) x)

theorem curveMarkedSource_translate {G : Type} [AddCommGroup G]
    (Q : G) (label : (Fin 2 → ZMod N) →+ G) (i : I) (x : Fin d → ZMod N)
    (v : CurveBoxBlock I → Fin 2 → ZMod N) (j : Option (Fin 2)) :
    gridBlock Q label (curveMarkedSource h i (x + curveSampleEmbed h v)) j =
    gridBlock Q label (curveMarkedSource h i x) j +
      label (j.elim (-v (.inl i)) (fun t => v (.inr (.inl t)))) := by
  cases j <;> simp only [curveMarkedSource,gridBlock,curveSamplePair,Pi.add_apply,
    Option.elim_none,Option.elim_some,neg_add,map_add]
  change ((x (h.symm .scalar) + curveSimultaneous h v (h.symm .scalar)).val • Q + _) = _
  rw [curveSimultaneous_scalar,add_zero,add_assoc]

variable [Fintype I] [DecidableEq I]

theorem curveTranslatedBad (bad : CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N))
    {C q : ℕ} (hb : ∀ b a, (bad b a).card ≤ C)
    (hq : Fintype.card (CurveBoxBlock I)*C*q ≤ N^2) (x : Fin d → ZMod N) :
    (univ.filter fun a => ¬curveBoxChartKeep h bad (x + curveSampleEmbed h a)).card * q ≤
      Fintype.card (CurveBoxBlock I → Fin 2 → ZMod N) := by
  let cut := fun b => univ.filter fun a : CurveBoxBlock I → Fin 2 → ZMod N =>
    curveBoxPair h b x + a b ∈ bad b (x (h.symm .scalar))
  have sub : (univ.filter fun a => ¬curveBoxChartKeep h bad (x + curveSampleEmbed h a)) ⊆
      univ.biUnion cut := by
    intro a ha
    by_contra hno
    apply (mem_filter.mp ha).2
    intro b hm
    rw [curveSamplePair,Pi.add_apply] at hm
    change _ ∈ bad b (x (h.symm .scalar) + curveSimultaneous h a (h.symm .scalar)) at hm
    rw [curveSimultaneous_scalar,add_zero] at hm
    exact hno (mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,hm⟩⟩)
  have point (b : CurveBoxBlock I) :
      (cut b).card * N^2 ≤ C * Fintype.card (CurveBoxBlock I → Fin 2 → ZMod N) := by
    let f := fun a : CurveBoxBlock I → Fin 2 → ZMod N =>
      if curveBoxPair h b x + a b ∈ bad b (x (h.symm .scalar)) then (1:ℕ) else 0
    have local₀ (a : CurveBoxBlock I → Fin 2 → ZMod N) :
        (∑ t : Fin 2 → ZMod N, f (a + fun _ => t)) ≤ C := by
      simp only [f,Pi.add_apply,← add_assoc]
      refine (Equiv.sum_comp (Equiv.addLeft (curveBoxPair h b x + a b))
        (fun t => if t ∈ bad b (x (h.symm .scalar)) then (1:ℕ) else 0)).le.trans ?_
      simpa using hb b (x (h.symm .scalar))
    have total := sum_le_sum (s := univ) (fun a _ => local₀ a)
    rw [sum_comm] at total
    have trans (t : Fin 2 → ZMod N) :
        (∑ a, f (a + fun _ => t)) = ∑ a, f a := Equiv.sum_comp (Equiv.addRight (fun _ => t)) f
    simp only [trans,sum_const,card_univ,smul_eq_mul,Fintype.card_fun,ZMod.card,Fintype.card_fin] at total
    unfold cut
    rw [card_filter,mul_comm,mul_comm C]
    simpa only [Fintype.card_fun,ZMod.card,Fintype.card_fin] using total
  apply le_of_mul_le_mul_right _ (pow_pos (NeZero.pos N) 2)
  rw [mul_right_comm]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le))) ?_
  rw [sum_mul]
  refine (Nat.mul_le_mul_right _ (sum_le_sum (s := univ) (fun b _ => point b))).trans ?_
  rw [sum_const,card_univ,smul_eq_mul,← mul_assoc,mul_right_comm,mul_comm]
  exact Nat.mul_le_mul_left _ hq

theorem curveTranslatedPoles {I : Type} [Fintype I] [LinearOrder I]
    (e : Fin d ≃ Col I (PairIndex I))
    {A D : Type} [AddCommGroup A] [AddCommGroup D]
    (β₀ : killedBy N D ≃+ ZMod N × ZMod N)
    (β : killedBy N A ≃+ ZMod N × ZMod N) (Q P : I → A)
    {q : ℕ} (hq : Fintype.card (CurveBoxBlock I)*(2*Fintype.card I+1)*q ≤ N^2)
    (x : Fin d → ZMod N) :
    (univ.filter fun a => ¬curveBoxPointKeep e β₀ β Q P (x + curveSampleEmbed e a)).card * q ≤
      Fintype.card (CurveBoxBlock I → Fin 2 → ZMod N) := by
  simp_rw [curveBoxPointKeep_iff]
  exact curveTranslatedBad e _ (curveBoxFailures_card β₀ β Q P) hq x

end
end Q484.JointCrystal

