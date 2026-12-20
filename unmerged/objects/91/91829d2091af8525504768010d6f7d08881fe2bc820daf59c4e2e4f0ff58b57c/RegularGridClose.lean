import Q484.ReceivingFull.MixedGridClose
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ReceivingFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

theorem regularGridClose {K F L T : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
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
      ∃ hx : (gridBlock Q label x a).1.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
      ∀ j, ‖σ (sectionValue C.U (C.coord j) (gridBlock Q label x a).1.toMul.left hx)‖ ≤ H)
    (q : MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ M)
    (A J : ℕ) (j : Fin l → ℕ) (hj : (∑ u, j u) ≤ J) :

    let P := mixedGridPolynomial e h C D label (markAddEquiv b x) A J q j
    let a := letterCoeff q (mixedCoordinates e h C D ((x.1.val:F)/N)
      (fun i => (gridBlock Q label x (i.map e)).1)) j
    let B := M * (max 1 H) ^ q.totalDegree / δ ^ J
    ‖σ a - eval v (MvPolynomial.map σ.toRingHom P)‖ ≤ B * (1/2 : ℝ) ^ (A+1) ∧
    ‖eval v (MvPolynomial.map σ.toRingHom P)‖ ≤ B := by
  let X := fun i : Option (Fin dim) => (gridBlock Q label x (i.map e)).1
  let Y := fun i : Option (Fin dim) => (gridBlock 0 label (markAddEquiv b x) (i.map e)).1
  have hm := congrArg Prod.fst (mixed_grid_shift E σ label Q z b shift x none)
  have hm' : receivingPoints E σ (X none) =
      receivingPoints E σ (Y none) + ep (fun i => σ ((x.1.val:F)/N) * v (.inl i)) := by
    change receivingPoints E σ (X none) = (x.1.val • z).1 + receivingPoints E σ (Y none) at hm
    rw [hm, hz, add_comm, map_div₀, map_natCast, map_natCast]
    rfl
  have hf : ∀ c, X (some c) = Y (some c) := by
    intro c
    unfold X Y
    rw [markAddEquiv_apply]
    rfl
  have ht' : ‖σ ((x.1.val:F)/N)‖ ≤ 1 := by simpa only [map_div₀,map_natCast] using ht
  have translated (i : Option (Fin dim)) (u : Fin n → L) (hu : ‖u‖ ≤ δ) :
      rowBound E C.U C.coord H (receivingPoints E σ (X i) + ep u) := by
    obtain ⟨hx,hb⟩ := goodRows (i.map e)
    obtain ⟨hm₀,hseries⟩ := ctrl D hD τ (X i) hx σ hb
    refine ⟨hm₀ u hu,?_⟩
    intro k
    rw [ambientEval_apply, ((hseries k).2 u hu).2]
    apply IsUltrametricDist.norm_tsum_le_of_forall_le
    intro m
    rw [norm_mul, norm_prod]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) ((hseries k).1 m)
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r _ => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm u r).trans hu) _
  have rx (i : Option (Fin dim)) : rowBound E C.U C.coord H (receivingPoints E σ (X i)) := by
    simpa only [zero, add_zero] using translated i 0 (by simpa using hd.le)
  have ry (i : Option (Fin dim)) : rowBound E C.U C.coord H (receivingPoints E σ (Y i)) := by
    cases i with
    | some r => rw [← hf]; exact rx _
    | none =>
      let u := fun i => σ ((x.1.val:F)/N) * v (.inl i)
      have hu : ‖u‖ ≤ δ := by
        apply (pi_norm_le_iff_of_nonneg hd.le).mpr
        intro i
        unfold u
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans ((hv _).trans (half_le_self hd.le))
      have hn : ‖-u‖ ≤ δ := by rwa [norm_neg]
      have eq : receivingPoints E σ (X none) + ep (-u) = receivingPoints E σ (Y none) := by
        change receivingPoints E σ (X none) = receivingPoints E σ (Y none) + ep u at hm'
        rw [hm', add_assoc, ← add u (-u) hu hn, add_neg_cancel, zero, add_zero]
      exact eq ▸ translated none (-u) hn
  exact mixed_row_close ctrl hD τ σ e h ((x.1.val:F)/N) X Y v zero hm' hf add hd hd1 ht' hv
    rx ry q hq A J j hj

end Q484.QuantTheta
