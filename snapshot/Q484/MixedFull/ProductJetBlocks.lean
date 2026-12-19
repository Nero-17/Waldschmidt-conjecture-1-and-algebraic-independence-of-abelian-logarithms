import Q484.MixedFull.ProductJet
import Q484.Local.GridBlocks
import Q484.Local.RightFactor

namespace Q484.Mixed
open Q484.Local Q484.Smooth Q484.Arch
open scoped Classical
noncomputable section
variable {G H R : Type} {d : ℕ} {t : H → ℕ}

def productJetIndex (e : G ≃ Σ g, Fin (t g)) (d J : ℕ) :
    JetIndex d J × G ≃ Σ g, Fin (t g) × JetIndex d J :=
  (Equiv.prodComm _ _).trans (gridBlockIndex e (JetIndex d J))

def productJetBlock [Zero R] (e : G ≃ Σ g, Fin (t g)) (J : ℕ)
    (a : G → (Fin d → ℕ) → R) (g : H) :
    Matrix (Fin (t g) × JetIndex d J) (Fin (t g) × JetIndex d J) R :=
  Matrix.of fun i j => if i.1 = j.1 then
    if j.2.val ≤ i.2.val then a (e.symm ⟨g,j.1⟩) (i.2.val - j.2.val) else 0
    else 0

theorem productJetBlock_zero [Zero R] (e : G ≃ Σ g, Fin (t g)) (J : ℕ)
    (a : G → (Fin d → ℕ) → R) (g : H) (i j : Fin (t g) × JetIndex d J)
    (hne : i.1 ≠ j.1) : productJetBlock e J a g i j = 0 := by
  simp [productJetBlock, hne]

theorem productJetBlock_diag [Zero R] (e : G ≃ Σ g, Fin (t g)) (J : ℕ)
    (a : G → (Fin d → ℕ) → R) (g : H) (i : Fin (t g)) (k r : JetIndex d J) :
    productJetBlock e J a g (i,k) (i,r) =
      if r.val ≤ k.val then a (e.symm ⟨g,i⟩) (k.val - r.val) else 0 := by
  simp [productJetBlock]

variable [DecidableEq G]

theorem productJet_blockDiagonal [Zero R] (J : ℕ) (a : G → (Fin d → ℕ) → R) :
    productJet J a = Matrix.blockDiagonal (fun y => Matrix.of fun i j : JetIndex d J =>
      if j.val ≤ i.val then a y (i.val - j.val) else 0) := by
  ext ⟨i,x⟩ ⟨j,y⟩ : 1
  by_cases h : x = y
  · subst y
    simp [productJet, shiftedJet, globalJetOrder, Matrix.blockDiagonal_apply]
  · simp [productJet, shiftedJet, globalJetOrder, Matrix.blockDiagonal_apply, h]

theorem productJet_sumGrid [Zero R] [DecidableEq H] (e : G ≃ Σ g, Fin (t g))
    (J : ℕ) (a : G → (Fin d → ℕ) → R) :
    productJet J a = sumGrid (productJetIndex e d J) (productJetBlock e J a) := by
  have h := gridPointBlocks e (fun y (i j : JetIndex d J) =>
    if j.val ≤ i.val then a y (i.val - j.val) else 0)
  ext ⟨i,x⟩ ⟨j,y⟩ : 1
  refine Eq.trans ?_ (congrArg (fun M => M (x,i) (y,j)) h)
  by_cases he : x = y <;> simp [productJet, shiftedJet, globalJetOrder, he]

theorem productJetBlock_right [Field R] (e : G ≃ Σ g, Fin (t g)) (J : ℕ)
    (a : G → (Fin d → ℕ) → R) (g : H) (x : Fin (t g) → R) (hx : Function.Injective x)
    (S : Finset (Fin (t g))) (c : ℕ) (hc : S.card ≤ c)
    (V : Matrix (Fin c) (Fin (t g)) R) :
    let C := 1 - rowTensor (JetIndex d J) (rowVandermonde x c * V)
    (1 - C).rank ≤ c * Fintype.card (JetIndex d J) ∧
    ∀ i ∈ S, ∀ k j, (productJetBlock e J a g * C) (i,k) j =
      (productJetBlock e J a g * rowTensor (JetIndex d J)
        (rowVandermonde x c * (rowLagrange x S c - V))) (i,k) j :=
  right_factor_rows x hx S c hc V _ (productJetBlock_zero e J a g)

end
end Q484.Mixed
