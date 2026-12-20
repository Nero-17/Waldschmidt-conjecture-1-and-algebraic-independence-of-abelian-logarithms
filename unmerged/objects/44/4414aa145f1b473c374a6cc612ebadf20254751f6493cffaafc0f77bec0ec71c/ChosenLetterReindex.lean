import Q484.MovingCompare.WordSize
import Q484.MixedFull.ProductJet
namespace Q484.MovingCompare
open Q484.Mixed Q484.Smooth Q484.Local Q484.Arch
variable {K X Y S : Type} [Field K] [NumberField K]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def WordSize.chosenReindex {n l : ℕ} {x W B : ℝ} {Z : S → Matrix X X K}
    {digits : Fin (n*l) × Bool → ℤ → List S}
    (h : WordSize (n:=n) (l:=l) x Z digits W B) (e : Y ≃ X) :
    WordSize (n:=n) (l:=l) x (fun s => (Z s).submatrix e e) digits W B :=
  { h with
    hden := fun a j hj s hs i k => h.hden a j hj s hs (e i) (e k)
    hall := fun a j hj s hs σ i k => h.hall a j hj s hs σ (e i) (e k)
    hB := by rw [Fintype.card_congr e]; exact h.hB }

theorem chosenLetterReindex (e : Y ≃ X) (Z : S → Matrix X X K)
    (U : Matrix X X K) (R W B : ℝ) (c len : ℕ)
    (hU : ((1-U).rank:ℝ)*R^31 ≤ Fintype.card X * (2*(c:ℝ)))
    (hw : ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List (Option S)),
      (∀ t y, (digits t y).length ≤ len) →
      Nonempty (WordSize (n:=n) (l:=l) x (fun s => Option.elim s 1 Z * U) digits W B)) :
    let Z' := fun s => (Z s).submatrix e e
    let U' := U.submatrix e e
    ((1-U').rank:ℝ)*R^31 ≤ Fintype.card Y * (2*(c:ℝ)) ∧
    ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List (Option S)),
      (∀ t y, (digits t y).length ≤ len) →
      Nonempty (WordSize (n:=n) (l:=l) x (fun s => Option.elim s 1 Z' * U') digits W B) := by
  intro Z' U'
  constructor
  · have eq : 1-U' = (1-U).submatrix e e := by
      change 1-U' = (1 : Matrix X X K).submatrix e e - U'
      rw [Matrix.submatrix_one_equiv]
    rw [eq,Matrix.rank_submatrix,Fintype.card_congr e]
    exact hU
  intro n l x digits hlen
  obtain ⟨h⟩ := hw x digits hlen
  have eq : (fun s => Option.elim s 1 Z' * U') =
      (fun s => (Option.elim s 1 Z * U).submatrix e e) := by
    funext s
    have he : Option.elim s 1 Z' = (Option.elim s 1 Z).submatrix e e := by
      cases s
      · exact (Matrix.submatrix_one_equiv e).symm
      · rfl
    rw [he]
    unfold U'
    rw [Matrix.submatrix_mul_equiv]
  rw [eq]
  exact ⟨h.chosenReindex e⟩

theorem chosenProductJetReindex {d J : ℕ} (e : Y ≃ X) (a : X → (Fin d → ℕ) → K) :
    let E := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
    (productJet J a).submatrix E E = productJet J (a ∘ e) := by
  intro E
  ext i j
  simp [productJet,shiftedJet,globalJetOrder,E]

#print axioms chosenLetterReindex
#print axioms chosenProductJetReindex
end Q484.MovingCompare

