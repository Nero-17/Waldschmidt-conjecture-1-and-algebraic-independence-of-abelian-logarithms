import Q484.JointCrystal.PureRawFrame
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

theorem pureRawLine (E : PsiAxis I → EllipticChart L)
    (hr : ∀ j, (axis.symm j).1 = Sum.inl (row j))
    (hg : ∀ a, (E a).g₂ = σ (g₂ a))
    (hy : ∀ a b, (E a).Y ((E a).q a b) = σ (t (col (axis ⟨a,b⟩))))
    (v : Fin d → ℂ) (x : ℂ → ℂ) (z r : ℂ → PsiAxis I → ℂ)
    (γ : ℂ → ∀ a, L a → ℂ) (u : ℂ) :
    let A := frameSum (pureRawFrame σ n e axis) v
    let V := fun c => manyEllipticValues E (x c) (z c) (r c) (γ c)
    HasDerivAt x A.scalar u →
    (∀ a, HasDerivAt (fun c => z c a) (A.z a) u) →
    (∀ a, HasDerivAt (fun c => r c a) (A.t a) u) →
    (∀ a b, HasDerivAt (fun c => γ c a b)
      (A.alpha a b - (E a).ζ ((E a).q a b) * A.z a + (E a).q a b * A.t a) u) →
    (∀ a, (E a).S (z u a) ≠ 0) →
    (∀ a b, (E a).S (z u a + (E a).q a b) ≠ 0) →
    (∀ a b, (E a).X (z u a) - (E a).X ((E a).q a b) ≠ 0) →
    ∀ j, HasDerivAt (fun c => psiChartValues axis (V c) j)
      (∑ i, v i * eval (psiChartValues axis (V u))
        (MvPolynomial.map σ (rawPsiManyField n g₂ t row col e i j))) u := by
  intro A V hx hz ht hγ h₀ h₁ h₂ j
  have h := affine_many_deriv E A x z r γ u hx hz ht hγ h₀ h₁ h₂ (pureRawIndex axis j)
  change HasDerivAt (fun c => affine (V c) (pureRawIndex axis j))
    (frameManyValue (fun a => (E a).g₂) (fun a b => (E a).Y ((E a).q a b))
      A (affine (V u)) (pureRawIndex axis j)) u at h
  simp only [pureRawIndex_eval,hg,hy,A,frameManyValue_sum,
    pureRawFrame_eval σ n g₂ t row col e axis (V u) hr] at h
  exact h

#print axioms pureRawLine
end
end Q484.JointCrystal

