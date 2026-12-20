import Q484.JointCrystal.PureRawDirectional
import Q484.HeightComplex.FrameManyChart
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Signed.Direct Q484.HeightGrid Q484.Height.MarkedProjection
open MvPolynomial Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (σ : F →+* ℂ) (n : ℕ) (g₂ : PsiAxis I → F)
    (t : I → F) (row col : J → I) (e : Fin d ≃ Col I J)
    {L : PsiAxis I → Type} (axis : Sigma L ≃ J)

def pureRawIndex : PsiGenerator I J → Unit × P L
  | .inl (.inl _) => x₀ L
  | .inl (.inr (.inl ir)) => ((),some (.inr (.inl ir)))
  | .inl (.inr (.inr (j,s))) => ((),some (.inr (.inr (axis.symm j,if s then 1 else 2))))
  | .inr j => ((),some (.inr (.inr (axis.symm j,0))))

theorem pureRawIndex_eval (V : Values (F:=ℂ) L) (j : PsiGenerator I J) :
    affine V (pureRawIndex axis j) = psiChartValues axis V j := by
  rcases j with (_ | (⟨i,r⟩ | ⟨j,s⟩)) | j
  · rfl
  · rfl
  · cases s <;> rfl
  · rfl

def pureRawFrame (i : Fin d) : Q484.Height.MarkedProjection.Frame L ℂ :=
  let v := fun j => σ (chosenPhysicalTangent (n:F) (Pi.single (e i) 1) j)
  ⟨v .scalar, fun a => v (chosenAxis a 0), fun a => v (chosenAxis a 1),
    fun a b => v (.center (axis ⟨a,b⟩))⟩

theorem pureRawFrame_eval (V : Values (F:=ℂ) L)
    (hr : ∀ j, (axis.symm j).1 = Sum.inl (row j))
    (i : Fin d) (j : PsiGenerator I J) :
    frameManyValue (fun a => σ (g₂ a)) (fun a b => σ (t (col (axis ⟨a,b⟩))))
      (pureRawFrame σ n e axis i) (affine V) (pureRawIndex axis j) =
    eval (psiChartValues axis V) (MvPolynomial.map σ (rawPsiManyField n g₂ t row col e i j)) := by
  rcases j with (_ | (⟨a,r⟩ | ⟨j,s⟩)) | j
  · simp [pureRawFrame,pureRawIndex,x₀,frameManyValue,rawPsiManyField,rawPsiField]
  · fin_cases r <;> simp [pureRawFrame,pureRawIndex,frameManyValue,rawPsiManyField,rawPsiField,
      psiChartValues,affine,coord,w,w',map_ofNat,add_comm]
  · have hw : V.W' (axis.symm j).1 = V.W' (.inl (row j)) := congrArg V.W' (hr j)
    have hz : chosenAxis (J:=J) (axis.symm j).1 0 = Col.log (row j) 0 := by rw [hr]; rfl
    cases s <;> simp [pureRawFrame,pureRawIndex,frameManyValue,rawPsiManyField,rawPsiField,
      psiChartValues,affine,coord,w',inv,y,yinv,hw,hz,map_ofNat] <;> ring <;> simp
  · have hw : V.W' (axis.symm j).1 = V.W' (.inl (row j)) := congrArg V.W' (hr j)
    have hz : chosenAxis (J:=J) (axis.symm j).1 0 = Col.log (row j) 0 := by rw [hr]; rfl
    simp [pureRawFrame,pureRawIndex,frameManyValue,rawPsiManyField,rawPsiField,
      psiChartValues,affine,coord,w',inv,hw,hz] <;> ring <;> simp

#print axioms pureRawFrame_eval
end
end Q484.JointCrystal


