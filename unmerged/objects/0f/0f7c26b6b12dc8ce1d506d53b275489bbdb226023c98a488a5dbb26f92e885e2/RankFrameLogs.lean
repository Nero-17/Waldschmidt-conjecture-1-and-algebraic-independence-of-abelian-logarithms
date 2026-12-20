import Q484.HeightFull.MarkedUnitMapPoint
import Q484.Signed.CMPointFree
namespace Q484.Height
open Q484.HeightFull Q484.Signed
open scoped Classical
set_option maxHeartbeats 1200000

theorem rankFrameLogs {I G K : Type} [AddCommGroup G] [Field K] [Algebra K ℂ]
    {g₂ g₃ : K} {S : ℂ → ℂ} {Λ : ℤ × ℤ →+ ℂ}
    (P : I → G) (free : LinearIndependent ℤ P)
    (f : G →+ (markedShort g₂ g₃).Point) (inj : Function.Injective f)
    (proj : ℂ →+ (markedShort (algebraMap K ℂ g₂) (algebraMap K ℂ g₃)).Point)
    (lg : (markedShort g₂ g₃).Point → ℂ)
    (law : ∀ a, proj (lg a) = markedMapPoint (algebraMap K ℂ) g₂ g₃ a)
    (zeros : ∀ z, S z = 0 ↔ proj z = 0)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z) :
    let logZ := fun i => lg (f (P i))
    ∀ (m : ℕ) (i : I),
      proj ((m : ℂ) * logZ i) = markedMapPoint (algebraMap K ℂ) g₂ g₃ (f (m • P i)) ∧
      (∃ a, Λ a = lg (f (m • P i)) - (m : ℂ) * logZ i) ∧
      (0 < m → S ((m : ℂ) * logZ i) ≠ 0 ∧ (∀ a, Λ a ≠ (m : ℂ) * logZ i) ∧
        S (lg (f (m • P i))) ≠ 0 ∧ ∀ a, Λ a ≠ lg (f (m • P i))) := by
  intro logZ m i
  have e : proj ((m : ℂ) * logZ i) = markedMapPoint (algebraMap K ℂ) g₂ g₃ (f (m • P i)) := by
    rw [← nsmul_eq_mul,map_nsmul,show proj (logZ i) = _ from law (f (P i)),map_nsmul,map_nsmul]
  refine ⟨e,(exactness _).mp ?_,?_⟩
  · rw [map_sub,law,e,sub_self]
  · intro hm
    have ne : markedMapPoint (algebraMap K ℂ) g₂ g₃ (f (m • P i)) ≠ 0 :=
      (map_ne_zero_iff _ (markedMapPoint_injective _ _ _)).mpr
        ((map_ne_zero_iff _ inj).mpr (cm_point_free free i m hm))
    have away (z : ℂ) (hz : proj z ≠ 0) : S z ≠ 0 ∧ ∀ a, Λ a ≠ z :=
      ⟨mt (zeros z).mp hz,fun a h => hz ((exactness z).mpr ⟨a,h⟩)⟩
    have h := away _ (e.symm ▸ ne : proj ((m : ℂ) * logZ i) ≠ 0)
    exact ⟨h.1,h.2,away _ (by rw [law]; exact ne)⟩

#print axioms rankFrameLogs
end Q484.Height
