import Q484.HeightFull.ChosenDirectPriced
namespace Q484.HeightGrid
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
theorem manyPairAtlasLift {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (R : ℝ) (hr : 0 ≤ R) (c : ℕ)
    (a : S → I → (Fin d → ℕ) → F)
    {V : Type} [Nonempty (JetIndex d J)]
    (poly : ↥(primesOverFinset place (𝓞 F)) → S → I → (Fin d → ℕ) → MvPolynomial V F)
    (hv : 0 ≤ recvHeight)
    (P M : ℝ) (hP : 0 ≤ P) (hM : 0 ≤ M) :
    let W := ↥(primesOverFinset place (𝓞 F))
    let Y := JetIndex d J × I
    let K := receiveField F q place
    let σ := fun v : W => algebraMap F (K v)
    let raw := fun u => productJet J (a u)
    ∀ (x : ∀ v : W, V → K v) (shift : W → Equiv.Perm I)
      (except : W → S → Finset I),
    let op := fun v u => waveShear (productPerm d J (shift v)) (productJet J (poly v u))
    let mask := fun v u => (Finset.univ (α := JetIndex d J)) ×ˢ except v u
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log q / Real.log 2)⌉₊ + 1
    ∀ (deleted : ℕ), (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J →
      localPair ((2:ℝ)^recvHeight) ((2:ℝ)^(-40*P)) (σ v (a u y j))
        (eval (x v) (MvPolynomial.map (σ v) (poly v u (shift v y) j)))) →
    ∀ U : Matrix Y Y F, ((1-U).rank:ℝ)*R^31 ≤ (Fintype.card Y:ℝ)*(2*(c:ℝ)) →
    (∀ v u i j, ‖σ v ((raw u * U) i j)‖ ≤ (2:ℝ)^M) →
    ∀ T : Matrix Y Y F, ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card Y:ℝ)*(2*(0:ℝ)) →
    0 < R → recvHeight ≤ M →
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q + Real.log (max 1 archLift)
    ∃ lift : W → S → Matrix Y Y F,
    let repl : W → S → Matrix Y Y (MvPolynomial V F) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C
    (∀ v u i j, ∃ t : 𝓞 F, ((q^(2*e):ℕ):F) * lift v u i j = algebraMap (𝓞 F) F t) ∧
    (∀ v u i j (τ : F →+* ℂ), ‖τ (lift v u i j)‖ ≤ archLift) ∧
    jointEnvelope (K := F) (fun t => ∃ v u i j, lift v u i j = t) costLift ∧
    (∀ v u, ((lift v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card Y : ℝ) * (2 * (c:ℝ) + 2 * (0:ℝ))) ∧
    ∀ v u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u * U) i j))
      (eval (x v) (MvPolynomial.map (σ v) (repl v u i j))) := by
  intro W Y K σ raw x shift except op mask e m deleted hbad hpair U hrU hL T hrT hR hm
  intro corr archLift costLift
  have hT0 : T = 1 := by
    have h0 : (1-T).rank = 0 := by
      by_contra hh
      have hpos := mul_pos (show (0:ℝ) < (1-T).rank by exact_mod_cast Nat.pos_of_ne_zero hh)
        (pow_pos hR 31)
      simpa using hpos.trans_le hrT
    exact (sub_eq_zero.mp (Matrix.rank_eq_zero.mp h0)).symm
  have hT : ∀ v i j, ‖σ v (T i j)‖ ≤ 1 := by
    intro v i j
    rw [hT0, Matrix.one_apply]
    split <;> simp
  have hbc : (2:ℝ)^recvHeight*1 ≤ (2:ℝ)^M := by
    rw [mul_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
  have hraw := fun v u y hy j hj => (hpair v u y hy j hj).1
  have ht := fun v u y hy j hj => (hpair v u y hy j hj).2.2
  have hb' : (2:ℝ)^(-40*P) ≤ (2:ℝ)^recvHeight :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hu : ∀ v u, (mask v u).card ≤ deleted := by
    intro v u
    simpa only [mask, Finset.card_product, Finset.card_univ] using hbad v u
  have hh' : ∀ v u i, i ∉ mask v u → ∀ j, ‖σ v (raw u i j)‖ ≤ (2:ℝ)^recvHeight := by
    rintro v u ⟨k,y⟩ hi ⟨r,z⟩
    have hy : y ∉ except v u := by simpa [mask] using hi
    by_cases hyz : y = z
    · subst z
      unfold raw
      rw [productJet_blockDiagonal, Matrix.blockDiagonal_apply]
      simp only [if_true, Matrix.of_apply]
      split
      · exact hraw v u y hy (k.val-r.val)
          ((Finset.sum_le_sum (fun i _ => Nat.sub_le (k.val i) (r.val i))).trans k.property.le)
      simp <;> positivity
    simp [raw,productJet_blockDiagonal, Matrix.blockDiagonal_apply, hyz] <;> positivity
  have he : ∀ v u i, i ∉ mask v u → ∀ j, ‖σ v (raw u i j) - eval (x v)
      (MvPolynomial.map (σ v) ((op v u i j)))‖ ≤ (2:ℝ)^(-40*P) := by
    intro v u i hi j

    exact productJet_close (J := J) (a u) (poly v u) (shift v) (σ v)
      (x v) (except v u) (by positivity) (ht v u) i hi j
  obtain ⟨lift,hden,harch,hj,hl0,_,pair⟩ := chosen_direct_erased q (receiveField F q place)
    σ x (vPrime (F := F) (NeZero.ne place)) (receive_compatible F q place)
    (receive_dense F q place) fw op raw U corr mask deleted M P hM hP hu
    _ _ hb' zero_le_one hbc
    (fun v i j => hT v (productPerm d J (shift v) i) (productPerm d J (shift v) j))
    hh' he hL

  have hl := fun v u => (hl0 v u).1.trans (hl0 v u).2
  have hlift (v : W) u : (lift v u).rank ≤ deleted + (1 - U).rank + (1 - T).rank := by
    have eq : 1 - corr v = (1 - T).submatrix (productPerm d J (shift v)) (productPerm d J (shift v)) := by
      ext i j
      simp [corr,waveShear,Matrix.one_apply]
    have h := hl v u
    change (lift v u).rank ≤ deleted + (1 - U).rank + (1 - corr v).rank at h
    rw [eq,Matrix.rank_submatrix] at h
    exact h
  refine ⟨lift,hden,harch,hj,?_,pair⟩
  intro v u
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (hlift v u))
    (pow_nonneg hr 31)
  push_cast at h
  linarith only [h,hrU,hrT]
#print axioms manyPairAtlasLift
end Q484.HeightGrid
