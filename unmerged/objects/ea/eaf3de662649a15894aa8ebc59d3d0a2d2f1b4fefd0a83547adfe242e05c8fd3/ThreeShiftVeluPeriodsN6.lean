import Q484.MixedSlots.ThreeShiftVeluFrame
import Q484.MixedSlots.ThreeShiftPeriods

namespace Q484.MixedSlots
open Q484.Crystal Q484.JointCrystal
open scoped PeriodPair
set_option maxHeartbeats 3000000

theorem threeShiftVeluPeriodsN6 {K L A G : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [AddCommGroup A] [AddCommGroup G]
    {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
    (s i : Fin 3) (exp : ℂ →+ G) (ker : ∀ z, exp z = 0 ↔ z ∈ (threeShiftPair d hi s).lattice)
    (H : AddSubgroup A) [Fintype H] [DecidableEq H] (ι : A →+ G) (inj : Function.Injective ι)
    (wide : ∀ z, exp z ∈ H.map ι ↔ z ∈ (threeShiftPair d hi i).lattice)
    (r : H → ℂ) (hr : ∀ h, exp (r h) = ι h.val)
    (j : K →+* ℂ) (a₂ : K) (X : A → K)
    (coords : ∀ h : H, h ≠ 0 → j (X h.val) = ℘[threeShiftPair d hi s] (r h) - j a₂ / 3) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, ∀ t : Fin 2,
      (d i).Λ (M 0 t,M 1 t) = threeShiftPeriods d hi s 0 t ∧
      (M 0 t : ℂ) * threeShiftPeriods d hi i 1 0 + (M 1 t : ℂ) * threeShiftPeriods d hi i 1 1 =
        j (∑ h ∈ Finset.univ.erase (0:H), (X h.val + a₂ / 3))*threeShiftPeriods d hi s 0 t +
        Fintype.card H * threeShiftPeriods d hi s 1 t := by
  obtain ⟨η,hη,e₀,e₁⟩ := threeShiftPeriods_shift d hi s
  obtain ⟨θ,hθ,f₀,f₁⟩ := threeShiftPeriods_shift d hi i
  have nz (a : Fin 3) (z : ℂ) (hz : z ∉ (threeShiftPair d hi a).lattice) : (d a).exp z ≠ 0 := by
    intro h
    apply hz
    change z ∈ ((threeShiftPair d hi a).lattice : Set ℂ)
    rw [← threeShiftPeriods_range d hi a]
    exact ((d a).exactness z).mp h
  have take (x : ℤ × ℤ) : ∃ y : ℤ × ℤ, (d i).Λ y = (d s).Λ x ∧
      θ y = j (∑ h ∈ Finset.univ.erase (0:H), (X h.val + a₂ / 3))*(d s).Λ x +
        Fintype.card H * η x := by
    have hs : (d s).Λ x ∈ ((threeShiftPair d hi s).lattice : Set ℂ) := by
      rw [← threeShiftPeriods_range d hi s]
      exact ⟨x,rfl⟩
    have ht : (d s).Λ x ∈ ((threeShiftPair d hi i).lattice : Set ℂ) :=
      (wide _).mp (by rw [(ker _).mpr hs]; exact (H.map ι).zero_mem)
    rw [← threeShiftPeriods_range d hi i] at ht
    obtain ⟨y,hy⟩ := ht
    refine ⟨y,hy,threeShiftVeluFrame _ _ exp ker H ι inj wide r hr j a₂ X coords _ _ _ hs
      (fun z hz => hη z (nz s z hz) x) ?_⟩
    intro z hz
    simpa only [hy] using hθ z (nz i z hz) y
  let b : Fin 2 → ℤ × ℤ := ![(1,0),(0,1)]
  choose y hy hq using fun t => take (b t)
  refine ⟨!![(y 0).1,(y 1).1; (y 0).2,(y 1).2],?_⟩
  have lin (v : ℤ × ℤ) : θ v = (v.1 : ℂ) * threeShiftPeriods d hi i 1 0 +
      (v.2 : ℂ) * threeShiftPeriods d hi i 1 1 := by
    have hv : v = v.1 • ((1,0) : ℤ × ℤ) + v.2 • ((0,1) : ℤ × ℤ) := by ext <;> simp
    exact (congrArg θ hv).trans (by rw [map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,f₀,f₁])
  intro t
  have eq := (lin (y t)).symm.trans (hq t)
  have eb : η (b t) = threeShiftPeriods d hi s 1 t := by fin_cases t; exact e₀; exact e₁
  rw [eb] at eq
  fin_cases t
  · exact ⟨hy 0, eq⟩
  · exact ⟨hy 1, eq⟩

#print axioms threeShiftVeluPeriodsN6
end Q484.MixedSlots

