import Q484.HeightFull.GridModelEquiv
import Q484.HeightFull.MarkedCurvePoints
import Q484.CrystalFull.JetModelInvariant
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "D" => (markedShort (W.c₄/12) (W.c₆/216))

theorem entry75ShortElliptic : (D).IsElliptic := by
  have h : (D).Δ = W.Δ := by
    have e := Q484.CrystalFull.jetModel_discriminant W
    generalize W.Δ = t at e ⊢
    simp only [markedShort,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    linear_combination e / 1728
  exact ⟨by rw [h]; exact W.isUnit_Δ⟩

variable (L : Type) [Field L] [CharZero L] [DecidableEq L] [Algebra K L]
local notation "B" => (W.baseChange L)

def entry75ShortBaseChange : (B).Point ≃+ ((D).baseChange L).Point := by
  letI : (D).IsElliptic := entry75ShortElliptic W
  letI : (B).IsElliptic := ⟨by change IsUnit (W.map (algebraMap K L)).Δ; rw [WeierstrassCurve.map_Δ]; exact W.isUnit_Δ.map _⟩
  letI : ((D).baseChange L).IsElliptic := ⟨by change IsUnit ((D).map (algebraMap K L)).Δ; rw [WeierstrassCurve.map_Δ]; exact (D).isUnit_Δ.map _⟩
  exact gridModelEquiv B ((D).baseChange L) (map_zero (algebraMap K L)) (map_zero (algebraMap K L))
    (map_zero (algebraMap K L))
    (by
      change algebraMap K L (-(W.c₄ / 12) / 4) = -(W.map (algebraMap K L)).c₄ / 48
      rw [WeierstrassCurve.map_c₄]
      simp only [map_div₀,map_neg,map_ofNat]
      ring)
    (by
      change algebraMap K L (-(W.c₆ / 216) / 4) = -(W.map (algebraMap K L)).c₆ / 864
      rw [WeierstrassCurve.map_c₆]
      simp only [map_div₀,map_neg,map_ofNat]
      ring)

theorem entry75ShortBaseChange_zero : entry75ShortBaseChange W L 0 = 0 := rfl

theorem entry75ShortBaseChange_some (x y : L) (h : (B).Nonsingular x y) :
    ∃ hn : ((D).baseChange L).Nonsingular (x + (B).b₂ / 12) (y + ((B).a₁ * x + (B).a₃) / 2),
      entry75ShortBaseChange W L (.some x y h) = .some _ _ hn := ⟨_,rfl⟩

theorem entry75ShortBaseChange_symm_some (x y : L) (h : ((D).baseChange L).Nonsingular x y) :
    ∃ hn : (B).Nonsingular (x - (B).b₂ / 12) (y - ((B).a₁ * (x - (B).b₂ / 12) + (B).a₃) / 2),
      (entry75ShortBaseChange W L).symm (.some x y h) = .some _ _ hn := ⟨_,rfl⟩

#print axioms entry75ShortBaseChange
#print axioms entry75ShortBaseChange_some
#print axioms entry75ShortBaseChange_symm_some
end
end Q484.JointCrystal
