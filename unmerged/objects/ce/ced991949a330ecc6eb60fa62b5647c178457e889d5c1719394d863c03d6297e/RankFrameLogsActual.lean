import Q484.HeightComplex.RankFrameLogXY
import Q484.HeightComplex.RankFrameImage
namespace Q484.Height
open Q484.HeightFull Q484.Signed
open scoped Classical
set_option maxHeartbeats 1800000
variable (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0) (K : Type) [Field K] [CharZero K] [Algebra K ℂ]
local notation "Gtwo" => algebraMap ℚ K ((W.c₄ : ℚ)/12)
local notation "Gthree" => algebraMap ℚ K ((W.c₆ : ℚ)/216)

theorem rankFrameLogsActual {I : Type} {S X Y : ℂ → ℂ} {Λ : ℤ × ℤ →+ ℂ}
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (proj : ℂ →+ (markedShort (algebraMap K ℂ Gtwo) (algebraMap K ℂ Gthree)).Point)
    (lg : (markedShort Gtwo Gthree).Point → ℂ)
    (law : ∀ a, proj (lg a) = markedMapPoint (algebraMap K ℂ) Gtwo Gthree a)
    (affine : ∀ z, S z ≠ 0 → ∃ h, proj z = .some (X z) (Y z/2) h)
    (zeros : ∀ z, S z = 0 ↔ proj z = 0)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z) :
    let f := rankFrameImage W hW K
    let logZ := fun i => lg (f (P i))
    ∀ (m : ℕ) (i : I),
      proj ((m : ℂ) * logZ i) = markedMapPoint (algebraMap K ℂ) Gtwo Gthree (f (m • P i)) ∧
      (∃ a, Λ a = lg (f (m • P i)) - (m : ℂ) * logZ i) ∧
      (0 < m → ∀ z, z = (m : ℂ) * logZ i ∨ z = lg (f (m • P i)) →
        S z ≠ 0 ∧ (∀ a, Λ a ≠ z) ∧
        X z = algebraMap K ℂ (algebraMap ℚ K (bernardiX (m • P i) + (W.b₂ : ℚ)/12)) ∧
        Y z = algebraMap K ℂ (algebraMap ℚ K (2 * bernardiY (m • P i) + (W.a₁ : ℚ) * bernardiX (m • P i) + W.a₃))) := by
  intro f logZ m i
  obtain ⟨e,d,h⟩ := rankFrameLogs (K:=K) (g₂:=Gtwo) (g₃:=Gthree) P free f (rankFrameImage_injective W hW K) proj lg law zeros exactness m i
  refine ⟨e,d,?_⟩
  intro hm z hz
  obtain ⟨s,t,u,v⟩ := h hm
  have hp : S z ≠ 0 ∧ (∀ a, Λ a ≠ z) ∧ proj z = markedMapPoint (algebraMap K ℂ) Gtwo Gthree (f (m • P i)) := by
    rcases hz with rfl|rfl
    · exact ⟨s,t,e⟩
    · exact ⟨u,v,law _⟩
  refine ⟨hp.1,hp.2.1,?_⟩
  have ne := cm_point_free free i m hm
  rw [← rankFrameImage_X W hW K _ ne,← rankFrameImage_Y W hW K _ ne]
  exact rankFrameLogXY (K:=K) (g₂:=Gtwo) (g₃:=Gthree) proj affine _ z hp.1 hp.2.2

#print axioms rankFrameLogsActual
end Q484.Height
