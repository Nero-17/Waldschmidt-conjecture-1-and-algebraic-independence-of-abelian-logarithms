import Q484.HeightComplex.MarkedArchOrientation
import Q484.HeightFull.VectorArchWp
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 250000
noncomputable section

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {c g₂ : K}
    (d : MarkedArchClassical E e s c g₂)

theorem markedArchSwap_wp : FW.wp (markedArchSwap d).periods = FW.wp d.periods := by
  let e := Equiv.prodComm ℤ ℤ
  have he (k : ℤ × ℤ) : FW.period (markedArchSwap d).periods k = FW.period d.periods (e k) :=
    add_comm ((k.1 : ℂ)*d.periods.b) ((k.2 : ℂ)*d.periods.a)
  have hz (k : ℤ × ℤ) : e k = 0 ↔ k = 0 := by change e k = e 0 ↔ _; exact e.injective.eq_iff
  funext z
  unfold FW.wp
  apply congrArg (fun t : ℂ => 1 / z^2 + t)
  refine Eq.trans ?_ (e.tsum_eq (fun k => if k = 0 then (0 : ℂ) else
    1 / (z - FW.period d.periods k)^2 - 1 / (FW.period d.periods k)^2))
  apply tsum_congr
  intro k
  simp only [hz,he]

theorem markedArchDirection (hx : d.X = FW.wp d.periods) :
    ∃ r : MarkedArchClassical E e s c g₂, 0 < (r.periods.a / r.periods.b).im ∧
      r.X = FW.wp r.periods ∧ r.X = d.X ∧ r.Y = d.Y ∧ r.S = d.S ∧ r.ζ = d.ζ ∧
      r.projC = d.projC ∧ r.expV = d.expV ∧ Set.range r.Λ = Set.range d.Λ ∧
      (r = d ∨ r = markedArchSwap d) := by
  have hb : d.periods.b ≠ 0 := by
    intro he
    exact one_ne_zero (d.periods.independent 0 1 (by simp [he])).2
  have hn : (d.periods.a / d.periods.b).im ≠ 0 := by
    intro h
    have he : ((d.periods.a / d.periods.b).re : ℂ) = d.periods.a / d.periods.b := by
      apply Complex.ext <;> simp [h]
    apply one_ne_zero (α := ℝ)
    apply (d.periods.independent 1 (-(d.periods.a/d.periods.b).re) _).1
    rw [Complex.ofReal_neg,he,neg_mul,div_mul_cancel₀ _ hb]
    simp
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨markedArchSwap d,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,Or.inr rfl⟩
    · change 0 < (d.periods.b / d.periods.a).im
      rw [← inv_div, Complex.inv_im]
      have hnz : d.periods.a / d.periods.b ≠ 0 := fun h' => hn (by rw [h']; rfl)
      exact div_pos (neg_pos.mpr h) (Complex.normSq_pos.mpr hnz)
    · rw [markedArchSwap_wp]
      exact hx
    · apply Set.ext; intro z
      change (∃ a, (markedArchSwap d).Λ a = z) ↔ ∃ a, d.Λ a = z
      rw [← (markedArchSwap d).exactness,← d.exactness]
      rfl
  · exact ⟨d,h,hx,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Or.inl rfl⟩
#print axioms markedArchDirection
end
end Q484.HeightFull




