import Q484.JointCrystal.PureRawJet
namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.FourierCut Q484.Local
open Filter Topology MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8192

variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (σ : F →+* ℂ) (n : ℕ) (g₂ : PsiAxis I → F)
    (c t : I → F) (row col : J → I) (e : Fin d ≃ Col I J)
    (u : I → Fin 3 → F) (ρ : J → Bool → F)
    [Fintype I] {L : PsiAxis I → Type} (axis : Sigma L ≃ J)

theorem pureRawChart (v : Fin d → Fin d → ℂ) (p : Fin d → ℂ)
    (V : (Fin d → ℂ) → Values (F := ℂ) L)
    (z : (Fin d → ℂ) → Unit × P L → ℂ)
    (hz : ∀ j, AnalyticAt ℂ (fun y => z y j) p)
    (he : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), z (p + ∑ i, w i • v i) = affine (V w))
    (h0 : ∀ j, psiChartValues axis (V 0) j = σ (rawPsiPoint x c row col u ρ j)) :
    let g := fun (s : MvPolynomial (PsiGenerator I J) F) w =>
      eval (psiChartValues axis (V w)) (MvPolynomial.map σ s)
    (∀ (w : Fin d → ℂ) s, ∀ᶠ a in 𝓝 (0 : ℂ),
      HasDerivAt (fun b : ℂ => g s (b • w))
        (∑ i, w i * g (∑ j, rawPsiManyField n g₂ t row col e i j * pderiv j s) (a • w)) a) →
    ∀ (q : MvPolynomial (Unit × P L) F) (k : Fin d → ℕ),
    σ (letterCoeff q (rawPsiManyCoord x n g₂ c t row col e u ρ axis) k) =
      holoMultiDeriv v k (conjugatePolynomial σ q z) p / ∏ j, ((k j).factorial : ℂ) := by
  intro g hd q k
  have hinit : ∀ s, g s 0 = σ (eval (rawPsiPoint x c row col u ρ) s) := by
    intro s
    unfold g
    induction s using MvPolynomial.induction_on with
    | C a => simp
    | add q r hq hr => simp only [map_add,hq,hr]
    | mul_X q j hq => simp only [map_mul,map_X,eval_X,hq,h0]
  have he' : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ j : Unit × P L,
      z (p + ∑ i, w i • v i) j = g (psiChartPoly axis (X j)) w := by
    filter_upwards [he] with w hw
    intro j
    unfold g
    rw [hw,psiChartPoly_eval,map_X,eval_X]
  refine pureRawJet x σ n g₂ c t row col e u ρ axis v p z g hinit hd ?_ he' q ?_ k
  · intro j
    let A : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
      { toFun := fun w => ∑ i, w i • v i
        map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul, smul_eq_mul] }
    have hb : AnalyticAt ℂ (fun w : Fin d → ℂ => p + ∑ i, w i • v i) 0 :=
      analyticAt_const.add (A.toContinuousLinearMap.analyticAt _)
    have hj : AnalyticAt ℂ (fun y => z y j) (p + ∑ i, (0 : Fin d → ℂ) i • v i) := by simpa using hz j
    exact (hj.comp (f := fun w : Fin d → ℂ => p + ∑ i, w i • v i) hb).congr
      (he'.mono fun _ hw => hw j)
  · suffices ∀ s : MvPolynomial (Unit × P L) ℂ, AnalyticAt ℂ (fun y => eval (z y) s) p from
      this (MvPolynomial.map σ q)
    intro s
    induction s using MvPolynomial.induction_on with
    | C a => simp only [eval_C]; exact analyticAt_const
    | add q r hq hr => simp only [map_add]; exact hq.add hr
    | mul_X q j hq => simp only [map_mul,eval_X]; exact hq.mul (hz j)

#print axioms pureRawChart
end
end Q484.JointCrystal
