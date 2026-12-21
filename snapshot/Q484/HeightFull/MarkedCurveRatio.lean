import Q484.HeightFull.MarkedCurveEnvelope
import Q484.HeightFull.MarkedUnitJoint
import Q484.AddChange.LetterSum
import Q484.AddChange.RatioEnvelope

namespace Q484.HeightFull
open Q484.Local Q484.Height.MarkedProjection Q484.AddChange
open scoped Classical
variable {F I : Type} [Field F] {K : I → Type}
set_option maxHeartbeats 1800000

theorem markedCurveRatioPlace {ok : Prop} (a : Values (F:=F) K)
    (v : F → ℝ) (hv₀ : v 0 = 0) (hv₁ : v 1 = 1) (H : ℝ) (hH : 0 ≤ H)
    (hx : ok → v a.X ≤ Real.exp H)
    (hb : ok → ∀ i, v (a.B i) ≤ Real.exp H)
    (hc : ok → ∀ z, markedCurveOutputs a z → v z ≤ Real.exp H)
    (units : ok → ∀ i j, ∃ A ≤ H,
      v (a.Y i j) ≤ Real.exp A ∧ v ((a.Y i j)⁻¹) ≤ Real.exp A) :
    ∀ j : Unit × P K, v (point ok a j.1 j.2 / point ok a j.1 (denom K j.1)) ≤ Real.exp H :=
  markedUnitRatioPlace a v hv₀ hv₁ H hH hx hb
    (fun h i => hc h _ (.inl ⟨i,rfl⟩))
    (fun h i => hc h _ (.inr (.inl ⟨i,rfl⟩)))
    (fun h i j => hc h _ (.inr (.inr ⟨i,j,rfl⟩))) units

theorem markedCurveRatioRows [NumberField F] [Fintype I] [∀ i, Fintype (K i)]
    {ok : Prop} (a : Values (F:=F) K) (H : ℝ) (hH : 0 ≤ H)
    (N : ℕ) (hN : 0 < N) (hlog : Real.log N ≤ H)
    (hx : ok → ∃ j : ℕ, j ≤ N ∧ (j:F) / N = a.X)
    (hb : ok → jointEnvelope (fun z => ∃ i, a.B i = z) H)
    (hc : ok → ∃ (g₂ g₃ : I → F) (t xp xm : ∀ i, K i → F) (D : ℝ),
      MarkedCurveEquations a g₂ g₃ t xp xm ∧ 4*D ≤ H ∧
      jointEnvelope (markedCurveInputs a g₂ g₃ t xp xm) D)
    (units : ok → ∃ h : (Σ i, K i) → ℝ, ∑ t, h t ≤ H ∧
      ∀ i j, jointEnvelope (fun z => a.Y i j = z ∨ (a.Y i j)⁻¹ = z) (h ⟨i,j⟩)) :
    jointEnvelope (K:=F) (fun z => ∃ j : Unit × P K,
      point ok a j.1 j.2 / point ok a j.1 (denom K j.1) = z) (7 * H) := by
  have curve (h : ok) : jointEnvelope (markedCurveOutputs a) H := by
    obtain ⟨_,_,_,_,_,_,he,hD,hb'⟩ := hc h
    exact (he.envelope hb').mono (fun _ hz => hz) hD
  refine markedUnitRatioRows a H hH ?_ hb ?_ ?_ ?_ units
  · intro h
    exact (ratioEnvelope (L:=F) N hN).mono (by rintro _ rfl; exact hx h) hlog
  · exact fun h => (curve h).mono (fun _ hz => .inl hz) le_rfl
  · exact fun h => (curve h).mono (fun _ hz => .inr (.inl hz)) le_rfl
  · exact fun h => (curve h).mono (fun _ hz => .inr (.inr hz)) le_rfl

#print axioms markedCurveRatioPlace
#print axioms markedCurveRatioRows
end Q484.HeightFull
