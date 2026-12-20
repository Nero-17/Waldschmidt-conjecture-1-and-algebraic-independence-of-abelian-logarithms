import Q484.SignedFull.DirectPsiRawHeight
import Q484.HeightFull.ChosenLocalIdeals
namespace Q484.Signed.Direct
open Q484.Height Q484.Local Q484.Height.MarkedProjection Q484.HeightGrid Q484.Smooth NumberField
open scoped Classical NumberField
set_option maxHeartbeats 1800000
variable {I J F R : Type} [Field F] [NumberField F]
    {L : PsiAxis I → Type} (axis : Sigma L ≃ J)
    (x : R → ChosenGenerator I J → F) (c : I → F) (row col : J → I)
    (u : R → I → Fin 3 → F) (ρ : R → J → Bool → F)

theorem rawPsiOrbitDen (ok : R → Prop) (a : R → Values (F:=F) L)
    (hx : ∀ t, ok t → x t (.inl ()) = (a t).X)
    (hf : ∀ t, ok t → ∀ i r, x t (.inr (.inl (.inr i,r))) =
      ![(a t).B (.inr i),(a t).W (.inr i),(a t).W' (.inr i)] r)
    (hu : ∀ t, ok t → ∀ i r, u t i r = ![(a t).W (.inl i),(a t).W' (.inl i),(a t).B (.inl i)] r)
    (hρ : ∀ t, ok t → ∀ j s, ρ t j s = if s then (a t).Y (axis.symm j).1 (axis.symm j).2
      else ((a t).Y (axis.symm j).1 (axis.symm j).2)⁻¹)
    (hr : ∀ j, (axis.symm j).1 = .inl (row j))
    (hc : ∀ t, ok t → ∀ j, (a t).U (axis.symm j).1 (axis.symm j).2 = (c (col j))⁻¹)
    (hzero : ∀ t, ¬ ok t → ∀ j, rawPsiPoint (x t) c row col (u t) (ρ t) j = 0)
    (good : FinitePlace F → R → Prop) (H G : ℝ) (f : FinitePlace F → ℝ)
    (hn : ∀ v, 0 ≤ f v) (cost : ∀ s, coefficientCost s f (fun _ => 0) ≤ G)
    (height : ∀ t, jointEnvelope (fun z => ∃ j, ratio (point (ok t) (a t)) j = z) H)
    (outside : ∀ (v : FinitePlace F) t, good v t → ∀ j,
      v (ratio (point (ok t) (a t)) j) ≤ Real.exp (f v)) :
    ∃ (D : R → Ideal (𝓞 F)) (B : Ideal (𝓞 F)),
      (∀ t, D t ≠ ⊥) ∧ B ≠ ⊥ ∧ (∀ t, normalizedLogNorm (D t) ≤ H) ∧
      normalizedLogNorm B ≤ G ∧
      (∀ t j, IdealClears (D t) (rawPsiPoint (x t) c row col (u t) (ρ t) j)) ∧
      ∀ v t, good v t → emultiplicity v.maximalIdeal.asIdeal (D t) ≤
        emultiplicity v.maximalIdeal.asIdeal B := by
  obtain ⟨D,B,hd,hb,nd,nb,clear,ord⟩ := chosenLocalIdeals
    (fun t z => ∃ j, ratio (point (ok t) (a t)) j = z) good H G f hn cost height
    (by rintro v t h _ ⟨j,rfl⟩; exact outside v t h j)
  refine ⟨D,B,hd,hb,nd,nb,?_,ord⟩
  intro t j
  apply clear t
  by_cases ht : ok t
  · exact rawPsiPoint_ratio axis (x t) c row col (u t) (ρ t) ht (a t)
      (hx t ht) (hf t ht) (hu t ht) (hρ t ht) hr (hc t ht) j
  · exact ⟨x₀ L, by simp [ratio,x₀,point,denom,ht,hzero t ht]⟩
#print axioms rawPsiOrbitDen
end Q484.Signed.Direct
