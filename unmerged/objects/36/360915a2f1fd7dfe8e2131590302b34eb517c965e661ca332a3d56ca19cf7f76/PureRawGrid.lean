import Q484.JointCrystal.PureRawFrame
import Q484.HeightComplex.FrameManyGrid
open Q484.FourierCut
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Signed.Direct Q484.HeightGrid Q484.Height.MarkedProjection
open MvPolynomial Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (σ : F →+* ℂ) (n : ℕ) (g₂ : PsiAxis I → F)
    (t : I → F) (row col : J → I) (e : Fin d ≃ Col I J)
    {L : PsiAxis I → Type} (axis : Sigma L ≃ J)

theorem pureRawGrid [Fintype I] [∀ i, Finite (L i)] (E : PsiAxis I → EllipticChart L)
    (hr : ∀ j, (axis.symm j).1 = Sum.inl (row j))
    (hg : ∀ a, (E a).g₂ = σ (g₂ a))
    (hy : ∀ a b, (E a).Y ((E a).q a b) = σ (t (col (axis ⟨a,b⟩))))
    (A : FrameForms L d) (M : Matrix (Fin d) (Fin d) ℂ)
    (hx : ∀ l, A.x (symbolDirections M l) = (pureRawFrame σ n e axis l).scalar)
    (hz : ∀ i l, A.z i (symbolDirections M l) = (pureRawFrame σ n e axis l).z i)
    (ht : ∀ i l, A.t i (symbolDirections M l) = (pureRawFrame σ n e axis l).t i)
    (hγ : ∀ i j l, A.γ i j (symbolDirections M l) =
      (pureRawFrame σ n e axis l).alpha i j - (E i).ζ ((E i).q i j) * (pureRawFrame σ n e axis l).z i +
      (E i).q i j * (pureRawFrame σ n e axis l).t i)
    (p : Fin d → ℂ) (h₀ : ∀ i, (E i).S (A.z i p) ≠ 0)
    (h₁ : ∀ i j, (E i).S (A.z i p + (E i).q i j) ≠ 0)
    (hne : ∀ i j, (E i).X (A.z i p) - (E i).X ((E i).q i j) ≠ 0) :
    let V := fun w : Fin d → ℂ => A.manyValues E (p + ∑ i, w i • symbolDirections M i)
    ∀ (w : Fin d → ℂ) j, ∀ᶠ a in 𝓝 (0 : ℂ),
      HasDerivAt (fun b : ℂ => psiChartValues axis (V (b • w)) j)
        (∑ i, w i * eval (psiChartValues axis (V (a • w)))
          (MvPolynomial.map σ (rawPsiManyField n g₂ t row col e i j))) a := by
  intro V w j
  have H := frameManyGrid (RingHom.id ℂ) (fun i => σ (g₂ i))
    (fun i b => σ (t (col (axis ⟨i,b⟩)))) (pureRawFrame σ n e axis)
    A E M (fun i => (hg i).symm) (fun i b => (hy i b).symm)
    hx hz ht hγ p h₀ h₁ hne w (pureRawIndex axis j)
  have hm (i : Fin d) : (pureRawFrame σ n e axis i).map (RingHom.id ℂ) =
      pureRawFrame σ n e axis i := rfl
  have he (V₀ : Values (F:=ℂ) L) := pureRawFrame_eval σ n g₂ t row col e axis V₀ hr
  simp only [FrameForms.manyChart,pureRawIndex_eval,frameManyW_eval,RingHom.id_apply,hm,
    he] at H
  exact H

#print axioms pureRawGrid
end
end Q484.JointCrystal


