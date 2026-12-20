import Q484.HeightFull.MarkedOrbitLocalLog
import Q484.HeightFull.LongFiniteIndex

namespace Q484.HeightFull
open Q484.HeightDisk PowerSeries
open scoped Classical
open Q484.Height Topology Filter
variable (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]) [E.IsElliptic]
    (W T : PowerSeries ℚ_[p])
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (log : E.toAffine.Point →+ ℚ_[p])
    (hl : ∀ z, ‖z‖ ≤ ((p:ℝ)^6)⁻¹ → log (longGroupPoint E W T z) = z)

include h1 h2 h3 h4 h6 hw hflow hl in
theorem markedOrbitLocalNZ (x y : ℚ_[p]) (h : E.toAffine.Nonsingular x y)
    (hx : (p:ℝ)^12 ≤ ‖x‖) : log (.some x y h) ≠ 0 := by
  obtain ⟨z,hz,he⟩ := (groupRange p E W T h1 h2 h3 h4 h6 hw hflow
    (.some x y h)).mpr (.inr ⟨x,y,h,rfl,hx⟩)
  intro hd
  rw [← he,hl z hz] at hd
  rw [hd,longGroupPoint_zero] at he
  cases he

include h1 h2 h3 h4 h6 hw hflow hl in
theorem markedOrbitLocalNZ_nhds [TopologicalSpace E.toAffine.Point] [T1Space E.toAffine.Point] :
    ∀ᶠ P in 𝓝 (0 : E.toAffine.Point), P ≠ 0 → log P ≠ 0 := by
  obtain ⟨_,_,_,_,H,_,_,hH⟩ := longGroupEquiv p E h1 h2 h3 h4 h6
  letI : Finite (E.toAffine.Point ⧸ H) := longQuotientFinite E.toAffine H ((p:ℝ)^12)
    (by positivity) (fun x y h hn => le_of_not_ge fun e => hn ((hH _).mpr (.inr ⟨x,y,h,rfl,e⟩)))
  letI : Finite log.ker := Finite.of_injective
    (fun a : log.ker => QuotientAddGroup.mk' H a.val) (by
      intro a b hab
      have hm : a.val - b.val ∈ H := by
        apply (QuotientAddGroup.eq_zero_iff _).mp
        change QuotientAddGroup.mk' H _ = 0
        rw [map_sub]
        exact sub_eq_zero.mpr hab
      apply Subtype.ext
      rcases (hH _).mp hm with he|⟨x,y,h,he,hx⟩
      · exact sub_eq_zero.mp he
      · exfalso
        apply markedOrbitLocalNZ p E W T h1 h2 h3 h4 h6 hw hflow log hl x y h hx
        rw [← he,map_sub,show log a.val = 0 from a.property,show log b.val = 0 from b.property,sub_self])
  have hf : Set.Finite {P | P ≠ 0 ∧ log P = 0} :=
    (Set.toFinite (log.ker : Set E.toAffine.Point)).subset fun _ h => h.2
  filter_upwards [hf.isClosed.isOpen_compl.mem_nhds (show (0 : E.toAffine.Point) ∈
    {P | P ≠ 0 ∧ log P = 0}ᶜ from fun h => h.1 rfl)] with P h hn he
  exact h ⟨hn,he⟩

#print axioms markedOrbitLocalNZ
#print axioms markedOrbitLocalNZ_nhds
end Q484.HeightFull
