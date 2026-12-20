import Q484.ReceivingFull.MixedGridClose
import Q484.MixedFull.IntegerTorusClose
import Q484.MixedFull.CenterCharacter
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

theorem actual_tail_product {K F L T : Type} [Fintype T] [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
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
    (x : FullGrid (Fin n ⊕ T) N) (ht : ‖(x.1.val : L)/N‖ ≤ 1)
    (goodRows : ∀ a : Option (Fin n ⊕ T),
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
    (j : Fin l → ℕ) (hj : (∑ u, j u) ≤ J) :
    let y := markAddEquiv b x
    let w := fun i => (weights i : F)
    let a := letterCoeff q (mixedCoordinates e h C D ((x.1.val:F)/N)
      (fun i => (gridBlock Q label x (i.map e)).1))
    let tor := torusJet (x.1.val • Q + label x.2.1).2.toMul χ w
    let poly := fun k : Fin l → ℕ => mixedGridPolynomial e h C D label y A (max J (∑ u, k u)) q k
    let torpoly := correctedTorusJet (Fin n) y.1.val N (label y.2.1).2.toMul χ t
      (markedWeight (Fin n) χ t w) A
    let bound := M * (max 1 H) ^ q.totalDegree / δ ^ J
    ‖σ (Q484.Mixed.jetConvolution a tor j) - eval v (MvPolynomial.map σ.toRingHom
      (Q484.Mixed.jetConvolution poly torpoly j))‖ ≤ bound * (1/2 : ℝ)^(A+1) * B^J := by
  intro y w a tor poly torpoly bound
  let φ := (eval v).comp (MvPolynomial.map σ.toRingHom)
  have hle (i : Fin l → ℕ) (hi : i ≤ j) : (∑ u, i u) ≤ J :=
    (Finset.sum_le_sum fun u _ => hi u).trans hj
  have hbase (i : Fin l → ℕ) (hi : i ≤ j) :
      ‖σ.toRingHom (a i) - φ (poly i)‖ ≤ bound * (1/2 : ℝ)^(A+1) ∧ ‖φ (poly i)‖ ≤ bound := by
    unfold poly
    rw [max_eq_left (hle i hi)]
    exact mixed_grid_close ctrl hD τ σ e h label Q z b v zero hz shift add hd hd1 hv x ht
      goodRows q hq A J i (hle i hi)
  have htor (i : Fin l → ℕ) (hi : i ≤ j) :
      ‖σ.toRingHom (tor i) - φ (torpoly i)‖ ≤ (1/2:ℝ)^(A+1)*B^J ∧
      ‖σ.toRingHom (tor i)‖ ≤ B^J := by
    have hsum : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
      funext a
      cases a <;> rfl
    have hh := integerTorusClose σ.toRingHom hp hsmall hd hd1 hrp (v ∘ Sum.inl)
      (v ∘ Sum.inr) (fun r => hv (.inr r)) χ hN y.1.val (label y.2.1).2.toMul
      (labelCharacterRoot label y.2.1) (x.1.val • Q + label x.2.1).2.toMul
      (centerCharacter σ label Q z b (v ∘ Sum.inr) shift hexp x) t weights i (hle i hi) hc hB hBr
    rw [hsum] at hh
    exact hh
  exact (Q484.Mixed.jetConvolution_close σ.toRingHom φ a tor poly torpoly hbase htor).trans
    (max_le le_rfl (by rw [mul_assoc]))

#print axioms actual_tail_product
end Q484.ReceivingFull

