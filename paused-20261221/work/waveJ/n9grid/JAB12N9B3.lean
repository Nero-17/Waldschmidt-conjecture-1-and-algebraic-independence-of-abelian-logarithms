import JAB12N9B2
import JResumeShiftJet
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

open Q484.Criterion

theorem commonTranslateGridJetAB {K F L : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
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
    (marked : ∀ w (x : FullGrid (Fin n) N), receivingPoints E (σ w) (gridBlock Q label x none) =
      receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) x) none) +
        ep (((x.1.val : L)/N) • v))
    (r D₀ : ℕ)
    (hgap : N ^ n + (n + 1) * D₀ * r < r * N ^ n)
    (hbudget :
      let both := fun y : FullGrid (Fin n) N => chartKeep C 0 label (discShear (b w) y) ∧
        ∀ j, rowBound E C.U C.coord H (receivingPoints E (σ w) (gridBlock Q label y j)) ∧
          rowBound E C.U C.coord H
            (receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) y) j))
      (Finset.univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ both (x + gridTorsionEmbed (Fin n) N a)).card * r * N ^ n ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N) * (N ^ n + (n+1)*D₀*r))
    (add : ∀ a b : Fin n → L, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b)

    (hd : 0 < δ) (hd1 : δ ≤ 1) (hv : ‖v‖ < δ/2)
    : ∃ a : Option (Fin n) → Fin n → ZMod N,
    let y := x + gridTorsionEmbed (Fin n) N a
    chartKeep C 0 label (discShear (b w) y) ∧
    ∀ (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (hq : ∀ m, ‖σ w (q.coeff m)‖ ≤ M)
    (A J : ℕ) (j : Fin l → ℕ) (hj : (∑ u, j u) ≤ J),
    ‖eval (discParameter v) (MvPolynomial.map (σ w).toRingHom (discLetter h C label
      (h.symm (.inl ())) (shiftBlock h) D q A J (discShear (b w) y) j)) -
      σ w (letterCoeff q (letterCoordinates C Q label
        (h.symm (.inl ())) (shiftBlock h) D y) j)‖ ≤
      M * (max 1 H) ^ q.totalDegree / δ ^ J * (1/2 : ℝ) ^ (A+1) := by
  let both := fun y : FullGrid (Fin n) N => chartKeep C 0 label (discShear (b w) y) ∧
    ∀ j, rowBound E C.U C.coord H (receivingPoints E (σ w) (gridBlock Q label y j)) ∧
      rowBound E C.U C.coord H (receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) y) j))
  have hlt := columnJointRows_strictAB (n := n) (N := N) (q := r) (D := D₀) hbudget hgap
  obtain ⟨a,ha⟩ : ∃ a : Option (Fin n) → Fin n → ZMod N,
      both (x + gridTorsionEmbed (Fin n) N a) := by
    by_contra hn
    have hall : (Finset.univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ both (x + gridTorsionEmbed (Fin n) N a)) = Finset.univ := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact iff_true_intro (fun h => hn ⟨a,h⟩)
    exact (not_lt_of_ge (congrArg Finset.card hall |>.trans Finset.card_univ).ge) hlt
  refine ⟨a,ha.1,?_⟩
  intro q hq A J j hj
  let y := x + gridTorsionEmbed (Fin n) N a
  have hN : ‖(N : L)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L) N, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpN)
  have ht : ‖(y.1.val : L) / N‖ ≤ 1 := by
    rw [norm_div, hN, div_one]
    exact (local_norm p L).2.2.2 y.1.val
  have small : ∀ t : L, ‖t‖ ≤ 1 → ‖t • v‖ < δ / 2 := by
    intro t ht'
    rw [norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ht') hv
  exact gridJetTransfer ctrl hD τ (σ w) h Q label y (discShear (b w) y) v
    rfl (fun _ => rfl) zero (marked w y) add hd hd1 ht small
    (fun i => (ha.2 i).1) (fun i => (ha.2 i).2) q hq A J j hj
end Q484.Local
