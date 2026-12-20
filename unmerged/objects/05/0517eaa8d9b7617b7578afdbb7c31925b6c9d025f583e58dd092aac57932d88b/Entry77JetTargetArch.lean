import Q484.Katz.Entry77JetTargetMass
namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull Q484.Signed.Direct MvPolynomial
open Q484.HeightGrid Q484.Smooth
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
variable {F L U Y : Type} [Field F] [CharZero F] [Field L] [Algebra L F] {d : ℕ}

theorem entry77JetTargetArch (v : Y → Values (F:=F) Entry77Labels)
    (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)
    (q : U → MvPolynomial Entry77Vars L) (B J D : ℕ) {A G H : ℝ}
    (hA : 0 ≤ A) (hG : 0 ≤ G) (hH : 0 ≤ H) (hB : 1 ≤ B)
    (hd : ∀ u, (q u).totalDegree ≤ D)
    (hq : ∀ (ψ : L →+* ℂ) u, simplexMass (MvPolynomial.map ψ (q u)) ≤ H)
    (hs : ∀ (ψ : L →+* ℂ) j, ‖ψ (a j).scalar‖ ≤ A)
    (hz : ∀ (ψ : L →+* ℂ) j i, ‖ψ ((a j).z i)‖ ≤ A)
    (ht : ∀ (ψ : L →+* ℂ) j i, ‖ψ ((a j).t i)‖ ≤ A)
    (hg : ∀ (ψ : L →+* ℂ) i, ‖ψ (g₂ i)‖ ≤ G)
    (hx : ∀ (σ : F →+* ℂ) y, ‖σ (v y).X‖ ≤ (B:ℝ))
    (hw : ∀ (σ : F →+* ℂ) y i, ‖σ ((v y).W i)‖ ≤ (B:ℝ))
    (hw' : ∀ (σ : F →+* ℂ) y i, ‖σ ((v y).W' i)‖ ≤ (B:ℝ))
    (hb : ∀ (σ : F →+* ℂ) y i, ‖σ ((v y).B i)‖ ≤ (B:ℝ)) :
    let archT := (((d:ℝ)+1)*(1+Fintype.card Entry77Aug * ((6+G)*(2*A)) * ((D+J*3:ℕ):ℝ)))^J * H *
        (B:ℝ)^(D+J*3)
    0 ≤ archT ∧ ∀ (τ : F →+* ℂ) u y k, (∑ i, k i) ≤ J → ∀ m,
      ‖τ ((entry77JetTargetPoly (v y) g₂ a (MvPolynomial.map (algebraMap L F) (q u)) k).coeff m)‖ ≤ archT := by
  intro archT
  refine ⟨by unfold archT; positivity, ?_⟩
  intro τ u y k hk m
  let ψ := τ.comp (algebraMap L F)
  have hdeg : (MvPolynomial.map (algebraMap L F) (q u)).totalDegree ≤ D := by
    have he : (MvPolynomial.map (algebraMap L F) (q u)).support = (q u).support := by
      ext i
      simp only [mem_support_iff,coeff_map,map_ne_zero_iff _ (algebraMap L F).injective]
    unfold totalDegree
    rw [he]
    exact hd u
  have hm : nodeMass τ.toRatAlgHom 1 (MvPolynomial.map (algebraMap L F) (q u)) ≤ H := by
    rw [gridNodeSimplex,MvPolynomial.map_map]
    exact hq ψ u
  have bound := entry77JetTargetMass τ.toRatAlgHom (v y) g₂ a _ 1 B J D hA hG hB hdeg hm
    (hs ψ) (hz ψ) (ht ψ) (hg ψ) (hx τ y) (hw τ y) (hw' τ y) (hb τ y) k hk
  rw [max_eq_right hB,gridNodeSimplex] at bound
  have ans := (simplexMass_partial _ {m}).trans bound
  rw [Finset.sum_singleton,coeff_map] at ans
  exact ans

#print axioms entry77JetTargetArch
end Q484.Katz
