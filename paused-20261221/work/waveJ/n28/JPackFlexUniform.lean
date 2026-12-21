import JPackFlexAffine
import JPackFlexThree
import JPackFlexDisk
namespace Q484.N28
open Q484.Crystal WeierstrassCurve.Affine

def FlexUniform {K : Type} [NormedField K] [CharZero K] (a e u r s t : K) : Prop :=
  ∃ (f df g dg : ℕ → K) (ρ : ℝ), LegendreTaylor a f df ∧ LegendreTaylor a g dg ∧
    localFrame a a f df g dg = !![1, 0; e, 1] ∧ 0 < ρ ∧
    ∀ z : K, ‖z-a‖ < ρ → (z ≠ 0 ∧ z ≠ 1 ∧
      (∀ v ∈ [f, df, g, dg], Summable (fun n : ℕ => v n * (z-a)^n)) ∧
      (∀ i : Fin 5, ‖longCoeff u r s t z i‖ ≤ 1 ∧
        ‖longCoeff u r s t z i - longCoeff u r s t a i‖ < 1) ∧ ‖longDisc u z‖ = 1) ∧
      (let V := Q484.Katz.entry77AffineCurve (flexCenter s u) (flexDirection r u) a z
       ‖V.Δ - (flexCenter s u).Δ‖ < 1 ∧ ‖V.Δ‖ = 1) ∧
      Q484.Katz.entry77AffineCurve (flexCenter s u) (flexDirection r u) a z =
        (⟨longCoeff u r s t z 0,longCoeff u r s t z 1,longCoeff u r s t z 2,
          longCoeff u r s t z 3,longCoeff u r s t z 4⟩ : WeierstrassCurve K)

set_option maxHeartbeats 1500000 in
theorem algebraic_flex_uniform {L K : Type} [Field L] [CharZero L] [IsAlgClosed L] [DecidableEq L]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] (ι : L →+* K)
    (ultra : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hp : ‖(2 : K)‖ < 1) (a₀ e₀ : L) (ha₀ : a₀ ≠ 0) (ha₁ : a₀ ≠ 1)
    (hj : ‖256*(1-ι a₀+(ι a₀)^2)^3/((ι a₀)^2*(ι a₀-1)^2)‖ ≤ 1) :
    ∃ r₀ s₀ t₀ u₀ : L,
      (∃ h : (legendreShiftModel a₀).toAffine.Nonsingular r₀ t₀,
        (Point.some r₀ t₀ h : (legendreShiftModel a₀).toAffine.Point) ≠ 0 ∧
        (3 : ℕ) • (Point.some r₀ t₀ h : (legendreShiftModel a₀).toAffine.Point) = 0) ∧
      FlexUniform (ι a₀) (ι e₀) (ι u₀) (ι r₀) (ι s₀) (ι t₀) := by
  obtain ⟨r₀,s₀,t₀,u₀,ht₀,hst₀,hs₀,hu₀,hn,hpoint⟩ := flex_three a₀ ha₀ ha₁
  refine ⟨r₀,s₀,t₀,u₀,hpoint,?_⟩
  let a := ι a₀
  let e := ι e₀
  let r := ι r₀
  let s := ι s₀
  let t := ι t₀
  let u := ι u₀
  have ha : a ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ha₀
  have ha1 : a ≠ 1 := by
    intro h
    exact ha₁ (ι.injective (h.trans (map_one ι).symm))
  have ht : t^2 = r*(r-1)*(r-a) := by simpa [t,r,a] using congrArg ι ht₀
  have h₂ : ι 2 = 2 := by rw [show (2 : L) = 1+1 by norm_num,map_add,map_one]; norm_num
  have h₃ : ι 3 = 3 := by rw [show (3 : L) = 2+1 by norm_num,map_add,h₂,map_one]; norm_num
  have hst : 2*s*t = 3*r^2-2*(1+a)*r+a := by simpa [s,t,r,a,h₂,h₃] using congrArg ι hst₀
  have hs : s^2 = 3*r-(1+a) := by simpa [s,r,a,h₃] using congrArg ι hs₀
  have hu : u^3 = 2*t := by simpa [u,t,h₂] using congrArg ι hu₀
  have hu0 : u ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hn
  have hd : a^2*(a-1)^2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 (sub_ne_zero.mpr ha1))
  have he := flex_j a r s t u (256*(1-a+a^2)^3/(a^2*(a-1)^2)) ht hst hs hu hu0
    (by rw [mul_assoc,div_mul_cancel₀ _ hd])
  obtain ⟨hx,hunit⟩ := flex_integral ultra hp _ _ hj he
  have hinit : InitializedDisk a e u r s t := by
    refine initializedDiskAtTwo ultra hp a e u r s t ?_ ?_
    · intro i
      fin_cases i
      · exact hx
      · change ‖(3*r-(1+a)-s^2)/u^2‖ ≤ 1
        rw [hs,sub_self,zero_div,norm_zero]
        exact zero_le_one
      · change ‖2*t/u^3‖ ≤ 1
        rw [← hu,div_self (pow_ne_zero 3 hu0),norm_one]
      · change ‖(3*r^2-2*(1+a)*r+a-2*s*t)/u^4‖ ≤ 1
        rw [hst,sub_self,zero_div,norm_zero]
        exact zero_le_one
      · change ‖(r*(r-1)*(r-a)-t^2)/u^6‖ ≤ 1
        rw [ht,sub_self,zero_div,norm_zero]
        exact zero_le_one
    · unfold longDisc
      rw [(flex_invariants a r s t u ht hst hs hu hu0).2]
      exact hunit
  obtain ⟨f,df,g,dg,R,hf,hg,hstart,hR,hall⟩ := hinit
  obtain ⟨ρ,hρ,hle,hΔ⟩ := flex_affine_disc a r s u hx hunit R hR
  refine ⟨f,df,g,dg,ρ,hf,hg,hstart,hρ,?_⟩
  intro z hz
  exact ⟨hall z (lt_of_lt_of_le hz hle),hΔ z hz,flex_affine_eq a r s t u z ht hst hs hu hu0⟩

end Q484.N28
