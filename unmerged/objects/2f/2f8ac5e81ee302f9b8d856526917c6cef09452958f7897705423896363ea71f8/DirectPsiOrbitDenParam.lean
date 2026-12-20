import Q484.HeightFull.MarkedFiniteCombine
namespace Q484.HeightFull
open NumberField Q484.Local Q484.AddChange Q484.Height.MarkedProjection Q484.Height.SigmaPeriods Real
open scoped Classical
set_option maxHeartbeats 1600000
variable {I L : Type} {K : I → Type} [Field L] [NumberField L]
    [Fintype I] [∀ i, Fintype (K i)]

theorem psiManyParameterFinite (u t : ∀ i, K i → L) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
      (W : I → WeierstrassCurve.Affine L),
      ∃ c : FinitePlace F → ℝ, (∀ v, 0 ≤ c v) ∧ (∀ s, coefficientCost s c (fun _ => 0) ≤ H) ∧
      ∀ (i : I) (j : K i) (P : ((W i).baseChange F).Point),
      markedX P = algebraMap L F (u i j) → markedY P = algebraMap L F (t i j) →
      ∀ v : FinitePlace F, v (gridParameter (W i) P) ≤ exp (c v) ∧ v ((gridParameter (W i) P)⁻¹) ≤ exp (c v) := by
  let fixed : (Σ i, K i) × Bool → L := fun p =>
    let x := -2 * u p.1.1 p.1.2 / t p.1.1 p.1.2
    if p.2 then x⁻¹ else x
  obtain ⟨H,hH,ext⟩ := Q484.Height.MarkedUnit.finite_weight fixed (fun _ : Empty => (1:Lˣ))
  refine ⟨H,hH,?_⟩
  intro F _ _ _ W
  obtain ⟨c,b,hc,hb,cost,_,_,fin,arch⟩ := ext F
  refine ⟨c,hc,?_,?_⟩
  · intro s
    refine le_trans ?_ (cost s)
    unfold coefficientCost
    exact add_le_add le_rfl (Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hb v) (by positivity))
  intro i j P hx hy v
  have eq : gridParameter (W i) P = algebraMap L F (-2 * u i j / t i j) := by
    rw [gridParameter,map_div₀,map_mul,map_neg,map_ofNat,← hx,← hy]
    cases P <;> rfl
  have inc (z : F) (hz : gridParameter (W i) P = z ∨ (gridParameter (W i) P)⁻¹ = z) :
      ∃ k, algebraMap L F (fixed k) = z := by
    rcases hz with rfl|rfl
    · exact ⟨(⟨i,j⟩,false),eq.symm⟩
    · refine ⟨(⟨i,j⟩,true),?_⟩
      change algebraMap L F ((-2 * u i j / t i j)⁻¹) = _
      rw [map_inv₀,eq]
  obtain ⟨k,hk⟩ := inc _ (.inl rfl)
  obtain ⟨l,hl⟩ := inc _ (.inr rfl)
  exact ⟨hk ▸ fin v k,hl ▸ fin v l⟩


#print axioms psiManyParameterFinite
end Q484.HeightFull
