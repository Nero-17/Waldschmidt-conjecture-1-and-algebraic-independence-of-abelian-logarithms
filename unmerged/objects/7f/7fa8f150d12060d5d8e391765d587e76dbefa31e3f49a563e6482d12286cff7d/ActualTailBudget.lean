import Q484.SignedFull.ActualTailMatrix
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
    [Nontrivtheorem actual_tail_budget (bits d J A : ℕ) (H δ prec : ℝ)
    (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hc : bits * Real.log 2 + d * Real.log (max 1 H) + J * Real.log (1/δ) ≤
      2 * prec * Real.log 2)
    (ha : 44 * prec ≤ A) :
    (2:ℝ)^bits * (max 1 H)^d / δ^J * (1/2:ℝ)^(A+1) * (1/δ)^J ≤
      (2:ℝ)^(-40*prec) := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hH : 0 < max 1 H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hh := Real.log_nonneg (le_max_left (1:ℝ) H)
  have hb := mul_nonneg (Nat.cast_nonneg bits) hlog.le
  have hg := mul_nonneg (Nat.cast_nonneg d) hh
  have ha' := mul_le_mul_of_nonneg_right ha hlog.le
  rw [show (2:ℝ)^bits * (max 1 H)^d / δ^J =
    (2:ℝ)^bits * (max 1 H)^d * (1/δ)^J by rw [div_pow,one_pow]; ring]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_rpow (by norm_num),
      Real.log_div (by norm_num) (by norm_num : (2:ℝ) ≠ 0), Real.log_one, Nat.cast_add, Nat.cast_one]
  linarith

theorem actual_tail_degree (J : ℕ) (prec : ℝ) (hp : 0 ≤ prec) (hj : (J:ℝ) ≤ prec) :
    let A := max J ⌈44 * prec⌉₊
    A ≤ ⌈82 * prec⌉₊ ∧ ((2*(A+J)+A+(A+J) : ℕ):ℝ) ≤ 179 * prec + 4 := by
  intro A
  have hj' : J ≤ ⌈44 * prec⌉₊ := Nat.cast_le (α := ℝ) |>.mp
    ((show (J:ℝ) ≤ 44 * prec by linarith).trans (Nat.le_ceil _))
  rw [show A = ⌈44 * prec⌉₊ from max_eq_right hj']
  refine ⟨Nat.ceil_mono (by linarith),?_⟩
  push_cast
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 44 * prec by positivity)]

theorem actual_tail_matrix_budget {K F L T : Type} [Fintype T] [DecidableEq T] [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n dim l : ℕ} {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ : ℝ}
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
    (bits d : ℕ) (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ (2:ℝ)^bits) (hdeg : q.totalDegree ≤ d)
    (J : ℕ)
    {p : ℕ} (hp : p.Prime) (hsmall : ‖(p : L)‖ < 1) (hN : ¬ p ∣ N)
    (hrp : δ ^ (p - 1) ≤ ‖(p : L)‖)
    (hexp : ∀ (j : Fin N) i, ((j.val • z).2.toMul i : L) =
      NormedSpace.exp (((j.val : L) / N) * v (.inr i)))
    (χ : T → ℤ) (t : Fin l) (weights : Fin l → ℤ)

    {I₀ J₀ : Type} (row col : J₀ → I₀) (scale : ℕ) (idx : Fin n ⊕ T → Option (MarkIndex I₀ J₀))
    (point : MarkParam I₀ J₀ → L) (hpoint : v = chartArgument row col scale point ∘ idx)
    (prec : ℝ) (hc : bits * Real.log 2 + d * Real.log (max 1 H) + J * Real.log (1/δ) ≤
      2 * prec * Real.log 2) :
    let A := max J ⌈44 * prec⌉₊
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
  intro A
  have hc' : bits * Real.log 2 + q.totalDegree * Real.log (max 1 H) + J * Real.log (1/δ) ≤
      2 * prec * Real.log 2 :=
    (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg)
      (Real.log_nonneg (le_max_left (1:ℝ) H))) _) _).trans hc
  exact actual_tail_matrix ctrl hD τ σ e h label Q z b v zero hz shift add hd hd1 hv
    except ht goodRows q hq A J (le_max_left _ _) hp hsmall hN hrp hexp χ t weights
    (1/δ) ((one_le_div hd).mpr hd1) (by rw [div_mul_cancel₀ _ hd.ne'])
    row col scale idx point hpoint prec
    (actual_tail_budget bits q.totalDegree J A H δ prec hd hd1 hc'
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))))

#print axioms actual_tail_matrix_budget
end Q484.ReceivingFull
