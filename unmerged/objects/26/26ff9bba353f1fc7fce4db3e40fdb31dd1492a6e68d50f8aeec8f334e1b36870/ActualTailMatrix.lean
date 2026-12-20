import Q484.SignedFull.ActualTailProduct
import Q484.MixedFull.DeletedRows
import Q484.MixedFull.ProductJet
import Q484.HeightFull.ChartArgument
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

open Q484.HeightGrid Q484.Crystal Q484.Arch
set_option maxHeartbeats 8500000
theorem actual_tail_matrix {K F L T : Type} [Fintype T] [DecidableEq T] [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n dim l : ℕ} {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ M : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ) (σ : F →ₐ[K] L)
    (e : Fin dim ≃ Fin n ⊕ T)
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))

    {N : ℕ} [NeZero N]
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (Q : vectorPoints E T F) (z : vectorPoints E T L)
    (b : Fin n ⊕ T → ZMod N) (v : Fin n ⊕ T → L)
    (zero : ep 0 = 0)
    (hz : ∀ j : ℕ, (j • z).1 = ep (((j : L) / N) • (v ∘ Sum.inl)))
    (shift : ∀ (j : ℕ) u, receivingVector E T σ (j • Q + label u) =
      j • z + receivingVector E T σ (label (u + j • b)))
    (add : ∀ s t : Fin n → L, ‖s‖ ≤ δ → ‖t‖ ≤ δ → ep (s + t) = ep s + ep t)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hv : ∀ u, ‖v u‖ ≤ δ/2)
    (except : Finset (FullGrid (Fin n ⊕ T) N)) (ht : ∀ x : FullGrid (Fin n ⊕ T) N, x ∉ except → ‖(x.1.val : L)/N‖ ≤ 1)
    (goodRows : ∀ x : FullGrid (Fin n ⊕ T) N, x ∉ except → ∀ a : Option (Fin n ⊕ T),
      rowBound E C.U C.coord H (receivingVector E T σ (gridBlock 0 label x a)).1 ∧
      rowBound E C.U C.coord H (receivingVector E T σ (gridBlock 0 label (markAddEquiv b x) a)).1 ∧
      rowBound E C.U C.coord H (receivingVector E T σ (gridBlock Q label x a)).1)
    (q : MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ M)
    (A J : ℕ) (hc : J ≤ A)
    {p : ℕ} (hp : p.Prime) (hsmall : ‖(p : L)‖ < 1) (hN : ¬ p ∣ N)
    (hrp : δ ^ (p - 1) ≤ ‖(p : L)‖)
    (hexp : ∀ (j : Fin N) i, ((j.val • z).2.toMul i : L) =
      NormedSpace.exp (((j.val : L) / N) * v (.inr i)))
    (χ : T → ℤ) (t : Fin l) (weights : Fin l → ℤ)
    (B : ℝ) (hB : 1 ≤ B) (hBr : 1 ≤ B * δ)
    {I₀ J₀ : Type} (row col : J₀ → I₀) (scale : ℕ) (idx : Fin n ⊕ T → Option (MarkIndex I₀ J₀))
    (point : MarkParam I₀ J₀ → L) (hpoint : v = chartArgument row col scale point ∘ idx)
    (prec : ℝ) (herr : M * (max 1 H) ^ q.totalDegree / δ ^ J *
      (1/2 : ℝ)^(A+1) * B^J ≤ (2:ℝ)^(-40*prec)) :
    let w := fun i => (weights i : F)
    let Z := fun x : FullGrid (Fin n ⊕ T) N => Q484.Mixed.jetConvolution
      (letterCoeff q (mixedCoordinates e h C D ((x.1.val:F)/N)
        (fun i => (gridBlock Q label x (i.map e)).1)))
      (torusJet (x.1.val • Q + label x.2.1).2.toMul χ w)
    let poly := fun y : FullGrid (Fin n ⊕ T) N => Q484.Mixed.jetConvolution
      (fun k : Fin l → ℕ => mixedGridPolynomial e h C D label y A (max J (∑ u, k u)) q k)
      (correctedTorusJet (Fin n) y.1.val N (label y.2.1).2.toMul χ t (markedWeight (Fin n) χ t w) A)
    let op := waveShear (productPerm l J (markAddEquiv b).toEquiv) (productJet J poly)
    let D₀ := op.map (fun f => eval point (MvPolynomial.map σ.toRingHom
      (chartSubstitution row col scale idx f)))
    let X := JetIndex l J × FullGrid (Fin n ⊕ T) N
    (∀ x ∉ except, ∀ j, (∑ u, j u) ≤ J →
      ‖σ (Z x j) - eval v (MvPolynomial.map σ.toRingHom (poly (markAddEquiv b x) j))‖ ≤ (2:ℝ)^(-40*prec)) ∧
    ∃ Dstar : Matrix X X L,
      ((productJet J Z).map σ.toRingHom - Dstar).rank ≤ Fintype.card (JetIndex l J) * except.card ∧
      ∀ i j, ‖Dstar i j - D₀ i j‖ ≤ (2:ℝ)^(-40*prec) := by
  intro w Z poly op D₀ X
  constructor
  · intro x hx j hj
    exact (actual_tail_product ctrl hD τ σ e h label Q z b v zero hz shift add hd hd1 hv
      x (ht x hx) (goodRows x hx) q hq A J hc hp hsmall hN hrp hexp χ t weights B hB hBr j hj).trans herr
  · have hclose := productJet_close (J := J) Z poly (markAddEquiv b).toEquiv σ.toRingHom v except
      (ε := (2:ℝ)^(-40*prec)) (by positivity) (fun x hx j hj =>
        (actual_tail_product ctrl hD τ σ e h label Q z b v zero hz shift add hd hd1 hv
          x (ht x hx) (goodRows x hx) q hq A J hc hp hsmall hN hrp hexp χ t weights B hB hBr j hj).trans herr)
    obtain ⟨Dstar,rank,tail⟩ := deleted_rows σ.toRingHom (productJet J Z) D₀
      ((Finset.univ (α := JetIndex l J)) ×ˢ except) (ε := (2:ℝ)^(-40*prec))
      (by positivity) (by
        intro i hi j
        simp only [D₀,Matrix.map_apply,chartSubstitution_eval,← hpoint]
        exact hclose i hi j)
    exact ⟨Dstar, by simpa only [Finset.card_product,Finset.card_univ] using rank, tail⟩

#print axioms actual_tail_matrix
end Q484.ReceivingFull
