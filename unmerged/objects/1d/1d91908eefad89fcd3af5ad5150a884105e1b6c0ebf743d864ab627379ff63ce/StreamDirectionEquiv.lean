import Q484.SingleCrystal.StreamDirectionGridLift
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.HeightGrid Q484.Crystal
open scoped Classical
noncomputable section

def streamDirectionEquiv (S : Type) [Fintype S] : S × Fin 5 ≃ MarkParam S (S × Fin 2) :=
  Fintype.equivOfCardEq (by
    simp only [MarkParam,MarkIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega)

def streamDirectionGridEquiv (S : Type) [Fintype S] (D : ℕ) :
    (MarkParam S (S × Fin 2) → Fin (D+1)) ≃ ManyNode S D where
  toFun := streamDirectionProject (streamDirectionEquiv S).toEmbedding
  invFun := fun y j => y ((streamDirectionEquiv S).symm j).1 ((streamDirectionEquiv S).symm j).2
  left_inv := by
    intro x
    funext j
    simp [streamDirectionProject]
  right_inv := by
    intro y
    funext i j
    simp [streamDirectionProject]

#print axioms streamDirectionGridEquiv
end
end Q484.CompareFull
