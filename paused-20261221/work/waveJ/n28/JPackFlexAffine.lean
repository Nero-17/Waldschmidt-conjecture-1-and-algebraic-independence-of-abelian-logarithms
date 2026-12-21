import JPackFlexDisk
import Q484.Katz.Entry77Disc26
namespace Q484.N28
open Q484.Katz WeierstrassCurve
noncomputable section
variable {K : Type*} [NormedField K] [CharZero K]

def flexCenter (s u : K) : WeierstrassCurve K := ⟨2*s/u,0,1,0,0⟩
def flexDirection (r u : K) : WeierstrassCurve K :=
  ⟨0,-1/u^2,0,(1-2*r)/u^4,-(r*(r-1))/u^6⟩

theorem flex_affine_eq (a r s t u z : K)
    (ht : t^2 = r*(r-1)*(r-a)) (hst : 2*s*t = 3*r^2-2*(1+a)*r+a)
    (hs : s^2 = 3*r-(1+a)) (hu : u^3 = 2*t) (hu0 : u ≠ 0) :
    entry77AffineCurve (flexCenter s u) (flexDirection r u) a z =
      (⟨longCoeff u r s t z 0,longCoeff u r s t z 1,longCoeff u r s t z 2,
        longCoeff u r s t z 3,longCoeff u r s t z 4⟩ : WeierstrassCurve K) := by
  have h₃ : 2*t/u^3 = 1 := by rw [← hu,div_self (pow_ne_zero 3 hu0)]
  unfold entry77AffineCurve
  congr 1 <;> simp [flexCenter,flexDirection,longCoeff,h₃,hs,hst,ht] <;> ring

theorem flex_center_disc (s u : K) :
    (flexCenter s u).Δ = (2*s/u)^3-27 := by
  simp only [Δ,b₂,b₄,b₆,b₈,flexCenter]
  ring

theorem flex_affine_disc [IsUltrametricDist K] (a r s u : K)
    (hx : ‖2*s/u‖ ≤ 1) (hd : ‖(2*s/u)^3-27‖ = 1)
    (R : ℝ) (hR : 0 < R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∀ z : K, ‖z-a‖ < ρ →
      let V := entry77AffineCurve (flexCenter s u) (flexDirection r u) a z
      ‖V.Δ - (flexCenter s u).Δ‖ < 1 ∧ ‖V.Δ‖ = 1 := by
  obtain ⟨ρ,hρ,hle,hall⟩ := entry77Disc26 (flexCenter s u) (flexDirection r u) a R hR
    hx (by simp [flexCenter]) (by simp [flexCenter]) (by simp [flexCenter])
    (by simp [flexCenter]) (by rw [flex_center_disc]; exact hd)
  refine ⟨ρ,hρ,hle,?_⟩
  intro z hz
  obtain ⟨_,_,_,_,_,hclose,_,_,_,_,_,hunit⟩ := hall z hz
  exact ⟨hclose,hunit⟩

end
end Q484.N28
