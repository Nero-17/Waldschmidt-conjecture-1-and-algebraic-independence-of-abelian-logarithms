import Q484.SignedFull.DirectPsiRawManyEndpoint
namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.HeightGrid Q484.Height.MarkedProjection
open scoped Classical
set_option maxHeartbeats 850000

theorem pureRawInitial {I J F : Type} [Field F] [CharZero F]
    (x : ChosenGenerator I J → F) (σ : F →+* ℂ)
    (c : I → F) (row col : J → I)
    (u : I → Fin 3 → F) (ρ : J → F)
    {L : PsiAxis I → Type} (axis : Sigma L ≃ J) (V : Values (F := ℂ) L)
    (hX : V.X = σ (x (.inl ())))
    (hm : ∀ i, ![V.W (.inl i),V.W' (.inl i),V.B (.inl i)] = σ ∘ u i)
    (hp : ∀ a r, ![V.B (.inr a),V.W (.inr a),V.W' (.inr a)] r =
       σ (x (.inr (.inl (.inr a,r)))))
    (hy : ∀ j, V.Y (axis.symm j).1 (axis.symm j).2 = σ (ρ j))
    (hw : ∀ j, V.W (axis.symm j).1 = V.W (.inl (row j)))
    (hu : ∀ j, V.U (axis.symm j).1 (axis.symm j).2 = (σ (c (col j)))⁻¹) :
    ∀ j, psiChartValues axis V j =
      σ (rawPsiPoint x c row col u (fun j s => if s then ρ j else (ρ j)⁻¹) j) := by
  intro j
  rcases j with (_ | (⟨i | a,r⟩ | ⟨j,s⟩)) | j
  · exact hX
  · fin_cases r
    · exact congrFun (hm i) 2
    · exact congrFun (hm i) 0
    · exact congrFun (hm i) 1
  · exact hp a r
  · cases s <;> simp [psiChartValues,rawPsiPoint,hy]
  · have hx : V.W (.inl (row j)) = σ (u (row j) 0) := congrFun (hm (row j)) 0
    simp only [psiChartValues,rawPsiPoint,hw,hu,hx,map_inv₀,map_sub]

#print axioms pureRawInitial
end Q484.JointCrystal
