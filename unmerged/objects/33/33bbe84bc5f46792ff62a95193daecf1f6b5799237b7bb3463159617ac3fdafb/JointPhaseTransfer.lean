import Q484.Local.DiscNumericTail
import Q484.Local.DeletedEval
import Q484.Local.DiscReceivingRows
import Q484.Local.DiscGridTransfer
import Q484.Local.DiscMatrixTransfer
import Q484.Local.DiscRowControl
import Q484.Local.DiscLetterTransfer
import Q484.Local.DiscOffsetSeries

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.CrystalFull
open Q484.Local
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem joint_disc_transfer {K F L : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ M : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ) (σ : F →ₐ[K] L)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (b : Fin n → ZMod N) (accept : FullGrid (Fin n) N → Prop) (v : Fin n → L)
    (zero : ep 0 = 0)
    (marked : ∀ x, receivingPoints E σ (gridBlock Q label x none) =
      receivingPoints E σ (gridBlock 0 label (discShear b x) none) + ep (((x.1.val : L)/N) • v))
    (add : ∀ a b : Fin n → L, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (ht : ∀ i : Fin N, ‖(i.val : L)/N‖ ≤ 1)
    (hv : ∀ u, ‖v u‖ ≤ δ/2)
    (ry : ∀ y, accept y → ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock 0 label y j)))
    (rx : ∀ x, accept (discShear b x) → ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock Q label x j)))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ M)
    (A J : ℕ) (S : Finset (Fin l → ℕ)) (hj : ∀ j ∈ S, (∑ u, j u) ≤ J)
    (p : Equiv.Perm (FullGrid (Fin n) N)) (bad : Finset (FullGrid (Fin n) N))
    (hbad : ∀ x, x ∉ bad → accept (discShear b x))
    {Y : Type} [Fintype Y] (idx : Y ≃ FullGrid (Fin n) N × ↥S) :
    let Φ := discShear b
    let a := discLetter h C label (h.symm (.inl ())) (shiftBlock h) D q A J
    let c := fun x => letterCoeff q (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D x)
    let B := M * (max 1 H) ^ q.totalDegree / δ ^ J
    ∃ R W : Matrix Y Y L,
      ((waveShear (shiftPerm S idx Φ) (shiftedJet S idx p a)).map
        (MvPolynomial.map σ.toRingHom)).map (eval (discParameter v)) =
        (shiftedJet S idx (Φ.trans (p.trans Φ.symm)) c).map σ.toRingHom + R + W ∧
      R.rank ≤ bad.card * S.card ∧
      (∀ i j, ‖W i j‖ ≤ B * (1/2 : ℝ)^(A+1)) ∧
      ∀ i j, (idx j).1 ∉ bad →
        ‖σ (shiftedJet S idx (Φ.trans (p.trans Φ.symm)) c i j)‖ ≤ B := by
  intro Φ a c B
  let T := ((waveShear (shiftPerm S idx Φ) (shiftedJet S idx p a)).map
    (MvPolynomial.map σ.toRingHom)).map (eval (discParameter v))
  let U := (shiftedJet S idx (Φ.trans (p.trans Φ.symm)) c).map σ.toRingHom
  let V₀ := shiftedJet S idx (Φ.trans (p.trans Φ.symm))
    (fun x j => if accept (Φ x) then σ (c x j)
      else eval (discParameter v) (MvPolynomial.map σ.toRingHom (a (Φ x) j)))
  have hm := (norm_nonneg _).trans (hq 0)
  have hH := le_max_left (1 : ℝ) H
  have hp : 0 ≤ B := by unfold B; positivity
  have bound : (∀ i j, ‖(V₀ - T) i j‖ ≤ B * (1/2 : ℝ)^(A+1)) ∧
      ∀ i j, accept (Φ (idx j).1) → ‖V₀ i j‖ ≤ B := by
    refine discMatrixTransfer S hj idx Φ p σ.toRingHom (discParameter v) a
      (fun x j => σ (letterCoeff q (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D x) j))
      accept (ε := B * (1/2 : ℝ)^(A+1)) (mul_nonneg hp (by positivity)) hp ?_ ?_
    · intro x hx j hj'
      exact discGridTransfer ctrl hD τ σ h Q label x (Φ x) v rfl (fun _ => rfl)
        zero (marked x) add ultra hd hd1 (ht x.1) hv (rx x hx) (ry _ hx) q hq A J j hj'
    intro x hx j hj'
    have hq' : ‖σ.toRingHom ((x.1.val : F)/N)‖ ≤ 1 := by
      simpa only [map_div₀, map_natCast] using ht x.1
    have hc := letterCoordinates_gauss C Q label (h.symm (.inl ())) (shiftBlock h) D x
      σ.toRingHom hd.le hd1 hH hq' (fun keep r t m =>
        (discRowGauss ctrl hD τ σ Q label x (rx x hx) keep r t m).trans (le_max_right 1 H))
    have he := discLetterGauss σ.toRingHom ultra q _ hd.le hH hc hq j
    unfold B
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le hd1 hj') (norm_nonneg _)).trans he
  
  
  have he (i j : Y) (hj : (idx j).1 ∉ bad) : V₀ i j = U i j := by
    have hk : accept (Φ (idx j).1) := hbad _ hj
    simp only [V₀,U,Matrix.map_apply,shiftedJet,Matrix.of_apply,if_pos hk]
    split <;> simp
  refine ⟨V₀-U,T-V₀,?_,?_,?_,?_⟩
  · change T = U + (V₀-U) + (T-V₀)
    abel
  · let X := (bad ×ˢ (Finset.univ (α := ↥S))).map idx.symm.toEmbedding
    have hc : X.card = bad.card * S.card := by simp [X]
    rw [← hc]
    apply offBox_rank
    intro j hj i
    have hn : (idx j).1 ∉ bad := by
      intro h
      apply hj
      exact Finset.mem_map.mpr ⟨idx j, Finset.mem_product.mpr
        ⟨h, Finset.mem_univ _⟩, idx.symm_apply_apply j⟩
    rw [Matrix.sub_apply, he i j hn, sub_self]
  · intro i j
    rw [Matrix.sub_apply,norm_sub_rev]
    exact bound.1 i j
  · intro i j hj
    change ‖U i j‖ ≤ B
    rw [← he i j hj]
    exact bound.2 i j (hbad _ hj)

theorem joint_disc_transfer_budget {K F L : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ) (σ : F →ₐ[K] L)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (b : Fin n → ZMod N) (accept : FullGrid (Fin n) N → Prop) (v : Fin n → L)
    (zero : ep 0 = 0)
    (marked : ∀ x, receivingPoints E σ (gridBlock Q label x none) =
      receivingPoints E σ (gridBlock 0 label (discShear b x) none) + ep (((x.1.val : L)/N) • v))
    (add : ∀ a b : Fin n → L, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (ht : ∀ i : Fin N, ‖(i.val : L)/N‖ ≤ 1)
    (hv : ∀ u, ‖v u‖ ≤ δ/2)
    (ry : ∀ y, accept y → ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock 0 label y j)))
    (rx : ∀ x, accept (discShear b x) → ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock Q label x j)))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (bits d : ℕ) (prec : ℝ)
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ (2 : ℝ)^bits) (hdeg : q.totalDegree ≤ d)
    (A J : ℕ) (S : Finset (Fin l → ℕ)) (hj : ∀ j ∈ S, (∑ u, j u) ≤ J)
    (budget : (bits:ℝ)*Real.log 2 + d*Real.log (max 1 H) + J*Real.log (1/δ) +
      40*prec*Real.log 2 ≤ ((A:ℝ)+1)*Real.log 2)
    (p : Equiv.Perm (FullGrid (Fin n) N)) (bad : Finset (FullGrid (Fin n) N))
    (hbad : ∀ x, x ∉ bad → accept (discShear b x))
    {Y : Type} [Fintype Y] (idx : Y ≃ FullGrid (Fin n) N × ↥S) :
    let Φ := discShear b
    let a := discLetter h C label (h.symm (.inl ())) (shiftBlock h) D q A J
    let c := fun x => letterCoeff q (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D x)
    let B := (2 : ℝ)^bits * (max 1 H) ^ d / δ ^ J
    ∃ R W : Matrix Y Y L,
      ((waveShear (shiftPerm S idx Φ) (shiftedJet S idx p a)).map
        (MvPolynomial.map σ.toRingHom)).map (eval (discParameter v)) =
        (shiftedJet S idx (Φ.trans (p.trans Φ.symm)) c).map σ.toRingHom + R + W ∧
      R.rank ≤ bad.card * S.card ∧
      (∀ i j, ‖W i j‖ ≤ (2 : ℝ)^(-40 * prec)) ∧
      ∀ i j, (idx j).1 ∉ bad →
        ‖σ (shiftedJet S idx (Φ.trans (p.trans Φ.symm)) c i j)‖ ≤ B := by
  intro Φ a c B
  obtain ⟨R,W,hEq,hR,hW,hU⟩ := joint_disc_transfer ctrl hD τ σ h Q label b accept v
    zero marked add ultra hd hd1 ht hv ry rx q hq A J S hj p bad hbad idx
  have hB : (2 : ℝ)^bits * (max 1 H)^q.totalDegree / δ^J ≤ B :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_max_left 1 H) hdeg) (by positivity)) (by positivity)
  refine ⟨R,W,hEq,hR,?_,fun i j hj => (hU i j hj).trans hB⟩
  intro i j
  exact (hW i j).trans ((mul_le_mul_of_nonneg_right hB (by positivity)).trans
    (discNumericTail bits d A J hd budget))

end Q484.CrystalFull

