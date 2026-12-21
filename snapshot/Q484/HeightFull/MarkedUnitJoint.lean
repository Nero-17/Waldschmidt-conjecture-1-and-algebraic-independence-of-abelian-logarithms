import Q484.HeightFull.MarkedUnitFull
import Q484.HeightFull.MarkedUnitClosed

namespace Q484.HeightFull
open Q484.Local Q484.Height.MarkedProjection Q484.Height.MarkedUnit Real
open scoped Classical
variable {F I : Type} [Field F] {K : I → Type}

theorem markedUnitRatioPlace {ok : Prop} (a : Values (F:=F) K)
    (v : F → ℝ) (hv₀ : v 0 = 0) (hv₁ : v 1 = 1) (H : ℝ) (hH : 0 ≤ H)
    (hx : ok → v a.X ≤ exp H)
    (hb : ok → ∀ i, v (a.B i) ≤ exp H)
    (hw : ok → ∀ i, v (a.W i) ≤ exp H)
    (hw' : ok → ∀ i, v (a.W' i) ≤ exp H)
    (hu : ok → ∀ i j, v ((a.W i - a.U i j)⁻¹) ≤ exp H)
    (units : ok → ∀ i j, ∃ A ≤ H,
      v (a.Y i j) ≤ exp A ∧ v ((a.Y i j)⁻¹) ≤ exp A) :
    ∀ j : Unit × P K, v (point ok a j.1 j.2 / point ok a j.1 (denom K j.1)) ≤ exp H := by
  refine markedRatioPlace a v hv₀ hv₁ H hH hx hb hw hw' hu ?_ ?_
  · intro h i j
    obtain ⟨A,hA,hy,_⟩ := units h i j
    exact hy.trans (Real.exp_le_exp.mpr hA)
  · intro h i j
    obtain ⟨A,hA,_,hy⟩ := units h i j
    exact hy.trans (Real.exp_le_exp.mpr hA)

theorem markedUnitRatioRows [NumberField F] [Fintype I] [∀ i, Fintype (K i)]
    {ok : Prop} (a : Values (F:=F) K) (H : ℝ) (hH : 0 ≤ H)
    (hx : ok → jointEnvelope (fun z => a.X = z) H)
    (hb : ok → jointEnvelope (fun z => ∃ i, a.B i = z) H)
    (hw : ok → jointEnvelope (fun z => ∃ i, a.W i = z) H)
    (hw' : ok → jointEnvelope (fun z => ∃ i, a.W' i = z) H)
    (hu : ok → jointEnvelope (fun z => ∃ i j, (a.W i - a.U i j)⁻¹ = z) H)
    (units : ok → ∃ h : (Σ i, K i) → ℝ, ∑ t, h t ≤ H ∧
      ∀ i j, jointEnvelope (fun z => a.Y i j = z ∨ (a.Y i j)⁻¹ = z) (h ⟨i,j⟩)) :
    jointEnvelope (K:=F) (fun z => ∃ j : Unit × P K,
      point ok a j.1 j.2 / point ok a j.1 (denom K j.1) = z) (7 * H) := by
  refine markedRatioRows a H hH hx hb hw hw' hu ?_ ?_
  · intro h
    obtain ⟨e,he,rows⟩ := units h
    exact (markedUnitAssembly a e H he rows).1
  · intro h
    obtain ⟨e,he,rows⟩ := units h
    exact (markedUnitAssembly a e H he rows).2

#print axioms markedUnitRatioPlace
#print axioms markedUnitRatioRows
end Q484.HeightFull
