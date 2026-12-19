import Q484.Crystal.ExceptionNeroFirstScalar
import Q484.Crystal.ExceptionNeroGateRational
import Q484.Crystal.ExceptionNeroPeriodCommon
import Q484.Crystal.ExceptionNeroPeterUnits

namespace Q484.Crystal.NeroFirstCopy
open Q484.General MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency true
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

variable {I J θ : Type} [Fintype J] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (B : I × Fin 4 → M₂)
    (T : Matrix (Fin d) (Fin d) (MvPolynomial θ ℚ))

def firstRealization : Prop :=
  ∀ z : I × Fin 5 → ℂ, ∃ t : θ → ℂ, ∃ G : I × Fin 4 → M₂,
    T.map (eval₂Hom (Rat.castHom ℂ) t) = physical w first G e ∧
      ∀ l, G l * B l = B l * fiveShears (fun j => z (l.1,j))

omit [Fintype J] in
theorem firstSL (realize : firstRealization w first e B T)
    (g : I → M₂) (hg : ∀ i, (g i).det = 1) :
    ∃ t : θ → ℂ, ∃ G : I × Fin 4 → M₂,
      T.map (eval₂Hom (Rat.castHom ℂ) t) = physical w first G e ∧
        ∀ l, G l * B l = B l * g l.1 := by
  choose z hz using fun i => fiveShears_surj _ (hg i)
  obtain ⟨t,G,hT,hG⟩ := realize (fun p => z p.1 p.2)
  exact ⟨t,G,hT,fun l => (hG l).trans (congrArg (fun M => B l * M) (hz l.1))⟩

theorem firstPeriodShift (realize : firstRealization w first e B T)
    (δ : ℂ) (hd : δ ≠ 0) (U : I → M₂) (hu : ∀ i, (U i).det = δ)
    (x : J × (Fin k → Fin 2) → ℂ) :
    ∃ (t : θ → ℂ) (c : ℂ), c ≠ 0 ∧
      (Q484.Tensor.tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) t))).mulVec
        (firstA w first B e (firstAct w U x)) = c • firstA w first B e x := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq δ (show 0 < (2 : ℕ) by decide)
  have hn : a ≠ 0 := fun h => hd (by rw [← ha, h]; norm_num)
  have det (i : I) : (a • (U i)⁻¹).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, ha, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv, hu, mul_inv_cancel₀ hd]
  obtain ⟨t,G,ht,hG⟩ := firstSL w first e B T realize _ det
  refine ⟨t,a^k,pow_ne_zero _ hn,?_⟩
  rw [ht]
  rw [firstA_action w first B e G (fun i => a • (U i)⁻¹) hG, firstAct_cancel w U (fun i => by rw [hu]; exact hd), map_smul]

theorem firstOrbit {L : Type} [Field L] [Algebra L ℂ]
    (realize : firstRealization w first e B T) :
    ∀ g : I → NeroSL L, ∃ t : θ → ℂ, ∀ x,
      (Q484.Tensor.tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) t))).mulVec
        (firstA w first B e (gateIota L _ x)) =
        firstA w first B e (gateIota L _ (firstAct w (fun i => (g i).val) x)) := by
  have aux (g : I → NeroSL L) (i : I) :
      ((g i).val.map (algebraMap L ℂ)).det = 1 := by
    exact ((algebraMap L ℂ).map_det (g i).val).symm.trans
      ((congrArg (algebraMap L ℂ) (g i).property).trans (map_one _))
  exact firstArrow w first e B (gateIota L _) (fun _ _ => rfl)
    (fun (g : I → NeroSL L) i => (g i).val) T
    (fun g => firstSL w first e B T realize (fun i => (g i).val.map (algebraMap L ℂ)) (aux g))

#print axioms firstPeriodShift
#print axioms firstOrbit
end Q484.Crystal.NeroFirstCopy
