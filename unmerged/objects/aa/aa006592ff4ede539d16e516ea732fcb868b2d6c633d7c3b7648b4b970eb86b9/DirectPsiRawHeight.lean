import Q484.SignedFull.DirectPsiRawFlowCoord
import Q484.HeightFull.MarkedRowBudget

namespace Q484.Signed.Direct
open Q484.Height Q484.Local Q484.Height.MarkedProjection Q484.HeightGrid
set_option maxHeartbeats 1600000
variable {I J F : Type} [Field F] [NumberField F]
    {L : PsiAxis I → Type} (axis : Sigma L ≃ J)
    (x : ChosenGenerator I J → F) (c : I → F) (row col : J → I)
    (u : I → Fin 3 → F) (ρ : J → Bool → F)

theorem rawPsiPoint_ratio {ok : Prop} (ho : ok) (a : Values (F:=F) L)
    (hx : x (.inl ()) = a.X)
    (hf : ∀ i r, x (.inr (.inl (.inr i,r))) =
      ![a.B (.inr i),a.W (.inr i),a.W' (.inr i)] r)
    (hu : ∀ i r, u i r = ![a.W (.inl i),a.W' (.inl i),a.B (.inl i)] r)
    (hρ : ∀ j s, ρ j s = if s then a.Y (axis.symm j).1 (axis.symm j).2
      else (a.Y (axis.symm j).1 (axis.symm j).2)⁻¹)
    (hr : ∀ j, (axis.symm j).1 = .inl (row j))
    (hc : ∀ j, a.U (axis.symm j).1 (axis.symm j).2 = (c (col j))⁻¹)
    (g : PsiGenerator I J) : ∃ k, ratio (point ok a) k = rawPsiPoint x c row col u ρ g := by
  rcases g with (_ | (⟨i,r⟩ | ⟨j,s⟩)) | j
  · exact ⟨x₀ L, by simp [ratio,x₀,point,denom,ho,coord,rawPsiPoint,hx]⟩
  · refine ⟨((),some (.inr (.inl (i,r)))),?_⟩
    cases i <;> fin_cases r <;> simp [ratio,point,denom,ho,coord,rawPsiPoint,hu,hf]
  · cases s
    · exact ⟨yinv L (axis.symm j).1 (axis.symm j).2,
        by simp [ratio,yinv,point,denom,ho,coord,rawPsiPoint,hρ]⟩
    · exact ⟨y L (axis.symm j).1 (axis.symm j).2,
        by simp [ratio,y,point,denom,ho,coord,rawPsiPoint,hρ]⟩
  · refine ⟨inv L (axis.symm j).1 (axis.symm j).2,?_⟩
    rw [(generators a ((valid ok a).mpr ho)).2.2.2.2.1, hc, hr]
    simp [rawPsiPoint,hu]

theorem rawPsiPoint_height {ok : Prop} (ho : ok) (a : Values (F:=F) L)
    (hx : x (.inl ()) = a.X)
    (hf : ∀ i r, x (.inr (.inl (.inr i,r))) =
      ![a.B (.inr i),a.W (.inr i),a.W' (.inr i)] r)
    (hu : ∀ i r, u i r = ![a.W (.inl i),a.W' (.inl i),a.B (.inl i)] r)
    (hρ : ∀ j s, ρ j s = if s then a.Y (axis.symm j).1 (axis.symm j).2
      else (a.Y (axis.symm j).1 (axis.symm j).2)⁻¹)
    (hr : ∀ j, (axis.symm j).1 = .inl (row j))
    (hc : ∀ j, a.U (axis.symm j).1 (axis.symm j).2 = (c (col j))⁻¹)
    {H : ℝ} (height : jointEnvelope (fun z => ∃ j, ratio (point ok a) j = z) H) :
    jointEnvelope (fun z => ∃ j, rawPsiPoint x c row col u ρ j = z) H := by
  refine height.mono ?_ le_rfl
  rintro _ ⟨g,rfl⟩
  exact rawPsiPoint_ratio axis x c row col u ρ ho a hx hf hu hρ hr hc g

open NumberField

theorem rawPsiRow_arch {Y V : Type} (pt : Y → V → F) {H : ℝ}
    (height : ∀ y, jointEnvelope (fun z => ∃ j, pt y j = z) H) :
    ∃ A : Y → InfinitePlace F → ℝ, (∀ y v, 0 ≤ A y v) ∧
      (∀ (v : InfinitePlace F) y j, ‖v.embedding (pt y j)‖ ≤ Real.exp (A y v)) ∧
      ∀ y, coefficientCost ∅ (fun _ => 0) (A y) ≤ H := by
  unfold jointEnvelope at height
  choose f a h using height
  refine ⟨a, fun y => (h y).2.1, fun v y j => (h y).2.2.2.1 v _ ⟨j,rfl⟩, ?_⟩
  intro y
  simpa [coefficientCost] using (h y).2.2.2.2 ∅

#print axioms rawPsiRow_arch
#print axioms rawPsiPoint_ratio
#print axioms rawPsiPoint_height
end Q484.Signed.Direct

