import Q484.HeightFull.TowerDivision
import Q484.Height.PeriodReduction
import Q484.Height.WeierstrassKummer

namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section
variable {I K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [IsAlgClosed L] (W : WeierstrassCurve.Affine K)
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v) (N : ℕ) (hn : N ≠ 0)
local notation "El" => Point (W.baseChange L)

def orbitBetti : killedBy N El ≃+ ZMod N × ZMod N :=
  algebraicBettiBasis W L exp Λ hexp hinj exactness N hn
    (torsionCountOfPeriods W exp Λ hexp hinj exactness N hn)

theorem orbitBetti_lift (D : killedBy N El) (w : ℤ × ℤ) :
    orbitBetti W exp Λ hexp hinj exactness N hn D = ((w.1 : ZMod N),(w.2 : ZMod N)) ↔
      complexPointEmbedding W L D.val = exp ((N : ℚ)⁻¹ • Λ w) := by
  let P := algebraicPeriod W L exp Λ hexp hinj exactness N hn
    (torsionCountOfPeriods W exp Λ hexp hinj exactness N hn) w
  have hb : orbitBetti W exp Λ hexp hinj exactness N hn P =
      ((w.1 : ZMod N),(w.2 : ZMod N)) := by
    unfold orbitBetti algebraicBettiBasis P
    rw [bettiBasis_apply]
    <;> rfl
  have hc : complexPointEmbedding W L P.val = exp ((N : ℚ)⁻¹ • Λ w) :=
    algebraicPeriod_complex W L exp Λ hexp hinj exactness N hn _ w
  rw [← hb,← hc, (orbitBetti W exp Λ hexp hinj exactness N hn).injective.eq_iff, (complexPointEmbedding_injective W L).eq_iff]
  exact Subtype.ext_iff

theorem orbitBetti_translate (Q : El) (D : killedBy N El) (v : ℂ)
    (hv : exp ((N : ℚ)⁻¹ • v) = complexPointEmbedding W L Q) (w : ℤ × ℤ) :
    orbitBetti W exp Λ hexp hinj exactness N hn D = ((w.1 : ZMod N),(w.2 : ZMod N)) ↔
      complexPointEmbedding W L (Q + D.val) = exp ((N : ℚ)⁻¹ • (v + Λ w)) := by
  rw [orbitBetti_lift,map_add,smul_add,map_add,hv,add_right_inj]

variable [DecidableEq K]

theorem orbitKummer_translate (P : I → W.Point) (q : I → El)
    (hq : ∀ i, N • q i = weierstrassBasePoint W L (P i))
    (g : weierstrassKernel W L N) (i : I) (v : ℂ)
    (hv : exp ((N : ℚ)⁻¹ • v) = complexPointEmbedding W L (q i)) (w : ℤ × ℤ) :
    letI := weierstrassKernelAction W L N
    weierstrassKummer W L N (orbitBetti W exp Λ hexp hinj exactness N hn) P q hq g i =
      ((w.1 : ZMod N),(w.2 : ZMod N)) ↔
    complexPointEmbedding W L (g • q i) = exp ((N : ℚ)⁻¹ • (v + Λ w)) := by
  letI := weierstrassKernelAction W L N
  let β := orbitBetti W exp Λ hexp hinj exactness N hn
  have h := orbitBetti_translate W exp Λ hexp hinj exactness N hn (q i)
    (β.symm (weierstrassKummer W L N β P q hq g i)) v hv w
  change β (β.symm _) = _ ↔ _ at h
  rw [AddEquiv.apply_symm_apply,← weierstrassKummer_diff,add_sub_cancel] at h
  exact h

end
end Q484.Height
