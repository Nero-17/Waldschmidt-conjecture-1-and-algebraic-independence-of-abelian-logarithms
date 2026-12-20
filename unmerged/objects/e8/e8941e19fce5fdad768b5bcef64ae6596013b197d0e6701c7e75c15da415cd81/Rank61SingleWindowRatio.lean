import Q484.SignedFull.DirectPsiRawHeight
import Q484.HeightFull.ChosenWindowPsiLabels
namespace Q484.Signed.Direct
open Q484.Height Q484.Local Q484.Height.MarkedProjection Q484.HeightGrid
set_option maxHeartbeats 1600000
variable {I J F : Type} [Field F] [NumberField F]
    {L : I ⊕ (Bool × Fin 2) → Type} (axis : Sigma L ≃ J)
    (x : ChosenGenerator I J → F) (c : I → F) (row col : J → I)
    (u : I → Fin 3 → F) (ρ : J → Bool → F)

theorem rank61SingleWindowRatio {ok : Prop} (ho : ok) (a : Values (F:=F) L)
    (hx : x (.inl ()) = a.X)
    (hf : ∀ i r, x (.inr (.inl (.inr i,r))) =
      ![a.B ((psiAxisEquiv I).symm (.inr i)),a.W ((psiAxisEquiv I).symm (.inr i)),a.W' ((psiAxisEquiv I).symm (.inr i))] r)
    (hu : ∀ i r, u i r = ![a.W (.inl i),a.W' (.inl i),a.B (.inl i)] r)
    (hρ : ∀ j s, ρ j s = if s then a.Y (axis.symm j).1 (axis.symm j).2
      else (a.Y (axis.symm j).1 (axis.symm j).2)⁻¹)
    (hr : ∀ j, (axis.symm j).1 = .inl (row j))
    (hc : ∀ j, a.U (axis.symm j).1 (axis.symm j).2 = (c (col j))⁻¹)
    (g : PsiGenerator I J) : ∃ k, ratio (point ok a) k = rawPsiPoint x c row col u ρ g := by
  rcases g with (_ | (⟨i,r⟩ | ⟨j,s⟩)) | j
  · exact ⟨x₀ L, by simp [ratio,x₀,point,denom,ho,coord,rawPsiPoint,hx]⟩
  · refine ⟨((),some (.inr (.inl ((psiAxisEquiv I).symm i,r)))),?_⟩
    cases i <;> fin_cases r <;> simp [ratio,point,denom,ho,coord,rawPsiPoint,hu,hf,psiAxisEquiv]
  · cases s
    · exact ⟨yinv L (axis.symm j).1 (axis.symm j).2,
        by simp [ratio,yinv,point,denom,ho,coord,rawPsiPoint,hρ]⟩
    · exact ⟨y L (axis.symm j).1 (axis.symm j).2,
        by simp [ratio,y,point,denom,ho,coord,rawPsiPoint,hρ]⟩
  · refine ⟨inv L (axis.symm j).1 (axis.symm j).2,?_⟩
    rw [(generators a ((valid ok a).mpr ho)).2.2.2.2.1, hc, hr]
    simp [rawPsiPoint,hu]


#print axioms rank61SingleWindowRatio
end Q484.Signed.Direct
