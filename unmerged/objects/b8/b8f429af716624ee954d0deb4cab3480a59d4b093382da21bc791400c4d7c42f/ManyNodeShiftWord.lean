import Q484.JointCrystal.ManyNodeProductError
import Q484.JointCrystal.ManyNodeJetMul
namespace Q484.JointCrystal
open Q484.Smooth Q484.Arch Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {G L : Type} [Fintype G] [DecidableEq G] {d : ℕ} (J : ℕ)
    (ψ : L → G → ℂ) (v : L → Fin d → ℂ)

theorem manyNodeShiftWord (l : L) (w : List L) :
    ((l::w).map fun a => globalShiftLetter J (ψ a) (v a)).prod =
      globalShiftLetter J ((l::w).map ψ).prod ((l::w).map v).sum := by
  have hs : ∀ a ∈ jetIndices d J, ∀ b, b ≤ a → b ∈ jetIndices d J := by
    intro a ha b hb
    exact (mem_jetIndices d J b).mpr (lt_of_le_of_lt
      (Finset.sum_le_sum (fun j _ => hb j)) ((mem_jetIndices d J a).mp ha))
  induction w generalizing l with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,ih a,List.map_cons ψ,List.prod_cons,
      List.map_cons v,List.sum_cons]
    exact manyNodeJetMul _ hs (globalJetOrder G d J) _ _ _ _

theorem manyNodeShiftWordError
    (U : L → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ) (cost : L → ℕ)
    {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (hv : ∀ l i j, ‖globalShiftLetter J (ψ l) (v l) i j‖ + δ ≤ B)
    (h : ∀ l, ∃ H E, U l = globalShiftLetter J (ψ l) (v l) + H + E ∧
      H.rank ≤ cost l ∧ ∀ i j, ‖E i j‖ ≤ δ)
    (l : L) (w : List L) :
    let s := l::w
    ∃ H E, (s.map U).prod = globalShiftLetter J (s.map ψ).prod (s.map v).sum + H + E ∧
      H.rank ≤ (s.map cost).sum ∧ ∀ i j, ‖E i j‖ ≤
        (Fintype.card (JetIndex d J × G) : ℝ)^s.length * (s.length + 1 : ℕ) * B^s.length * δ := by
  have t := manyNodeProductError U (fun a => globalShiftLetter J (ψ a) (v a))
    cost hB hd hv h (l::w)
  rw [manyNodeShiftWord J ψ v l w] at t
  exact t

#print axioms manyNodeShiftWordError
end
end Q484.JointCrystal
