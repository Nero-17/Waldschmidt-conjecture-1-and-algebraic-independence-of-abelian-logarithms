import GridJet
import RowQ
import RowY
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

open Q484.Criterion

theorem markedGridJetTransfer {K F L : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ M : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ) {Places : Type} (σ : Places → F →ₐ[K] L) (w : Places)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (hpN : ¬ p ∣ N)
    (b : Places → Fin n → ZMod N) (x : FullGrid (Fin n) N) (v : Fin n → L)
    (zero : ep 0 = 0)
    (inside : E.ambientPoints L → Prop)
    (disk : ∀ Y : E.ambientPoints L, N • Y = 0 → inside Y →
      ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord H (Y + ep (t • v)))
    (marked : ∀ w (x : FullGrid (Fin n) N), receivingPoints E (σ w) (gridBlock Q label x none) =
      receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) x) none) +
        ep (((x.1.val : L)/N) • v))
    (accept : Places → FullGrid (Fin n) N → Prop)
    (chart : ∀ w y, accept w y → ∀ j,
      inside (receivingPoints E (σ w) (gridBlock 0 label y j)))
    (ha : accept w (discShear (b w) x))
    (add : ∀ a b : Fin n → L, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b)

    (hd : 0 < δ) (hd1 : δ ≤ 1) (ht : ‖(x.1.val : L)/N‖ ≤ 1)
    (small : ∀ t : L, ‖t‖ ≤ 1 → ‖t • v‖ < δ/2)
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (hq : ∀ m, ‖σ w (q.coeff m)‖ ≤ M)
    (A J : ℕ) (j : Fin l → ℕ) (hj : (∑ u, j u) ≤ J) :
    ‖eval (discParameter v) (MvPolynomial.map (σ w).toRingHom (discLetter h C label
      (h.symm (.inl ())) (shiftBlock h) D q A J (discShear (b w) x) j)) -
      σ w (letterCoeff q (letterCoordinates C Q label
        (h.symm (.inl ())) (shiftBlock h) D x) j)‖ ≤
      M * (max 1 H) ^ q.totalDegree / δ ^ J * (1/2 : ℝ) ^ (A+1) := by
  have rx := grid_row_q_marked_parameter E p hpN Q b C.U C.coord H σ label ep
    zero v inside disk marked accept chart w x ha
  have ry := grid_row_y_zero_parameter E C.U C.coord H σ label ep
    zero v inside disk accept chart w (discShear (b w) x) ha
  exact gridJetTransfer ctrl hD τ (σ w) h Q label x (discShear (b w) x) v
    rfl (fun _ => rfl) zero (marked w x) add hd hd1 ht small rx ry q hq A J j hj

end Q484.Local
#print axioms Q484.Local.markedGridJetTransfer
