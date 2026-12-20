import Q484.HeightFull.RankStop63JointAt
namespace Q484.Height
open Filter Topology PowerSeries Q484.Signed Q484.Mixed Q484.Crystal Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
private theorem retained {I K : Type} [LinearOrder I] [Field K] [CharZero K]
    (q t : I → K) (g h : PairIndex I → K) (b : ℚ)
    (formula : ∀ z, h z = g z - t z.val.1 * q z.val.2 -
      algebraMap ℚ K b * q z.val.1 * q z.val.2)
    (hm : AlgebraicIndependent ℚ (Sum.elim
      (fun p : I × Fin 2 => if p.2 = 0 then q p.1 else t p.1) g)) :
    AlgebraicIndependent ℚ (Sum.elim (Sum.elim q t) h) := by
  let f : (I ⊕ I) ⊕ PairIndex I → MarkIndex I (PairIndex I) :=
    Sum.elim (Sum.elim (fun k => Sum.inl (k,0)) (fun k => Sum.inl (k,1))) Sum.inr
  have hf : Function.Injective f := by
    rintro ((i | i) | i) ((j | j) | j) <;> simp [f]
  have ind : AlgebraicIndependent ℚ (Sum.elim (Sum.elim q t) g) := by
    convert hm.comp f hf using 1
    funext z
    rcases z with (k | k) | k <;> simp [f]
  let poly : PairIndex I → MvPolynomial (I ⊕ I) ℚ := fun z =>
    MvPolynomial.X (Sum.inr z.val.1) * MvPolynomial.X (Sum.inl z.val.2) +
      MvPolynomial.C b * MvPolynomial.X (Sum.inl z.val.1) * MvPolynomial.X (Sum.inl z.val.2)
  have e : (fun z => g z - MvPolynomial.aeval (Sum.elim q t) (poly z)) = h := by
    funext z
    simp [poly,formula z,sub_add_eq_sub_sub]
  have all := jointTranslate (Sum.elim q t) g poly ind
  rw [e] at all
  exact all

local instance rank63MarkedPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
theorem rankStop63MarkedJointAt {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [top : ∀ w, TopologicalSpace (bernardiFibre W w)] [IsTopologicalAddGroup (bernardiFibre W p)]
    [CompactSpace (bernardiFibre W p)] [T2Space (bernardiFibre W p)]
    [TotallyDisconnectedSpace (bernardiFibre W p)]
    (topology : ∀ w, top w = rankProjectiveTopology W w)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
    (eq : ∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
      q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A))
    (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (hl : NormalizedLog p.val (RingHom.id ℚ_[p.val]) l)
    (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val])
    (hh : BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
      (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R) (q B))) h)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (run : ∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧ k ∣ m ∧
      rank63Batch (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
        (rank63Frame W p.val (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R) l q P m)) :
    ∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧ k ∣ m ∧
      let s := fun i => ((-2 * (bernardiX (m • P i) + (W.b₂ : ℚ)/12) /
        (2 * bernardiY (m • P i) + (W.a₁ : ℚ) * bernardiX (m • P i) + W.a₃) : ℚ) : ℚ_[p.val])
      let t := fun i => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val]))
        (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R) ((m : ℚ_[p.val]) * q (P i)) - 1 / s i
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra ℚ_[p.val] T],
        AlgebraicIndependent F (algebraMap ℚ_[p.val] T ∘ Sum.elim
          (Sum.elim (fun i => q (m • P i)) t)
          (fun z : PairIndex I => (m : ℚ_[p.val])^2 * heightPolar h (P z.val.1) (P z.val.2))) := by
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hlift⟩ := rankAnalyticLift W topology p
  have origin := bernardi_actual_topology W p.val x y z cx cy cz hx hy hz hlift
  have hq : Tendsto q (comap (bernardiActualPoint W p.val) (𝓝 0)) (𝓝 0) :=
    ((bernardi_actual_log W p.val d origin).1.comp (show Tendsto (bernardiActualPoint W p.val)
      (comap (bernardiActualPoint W p.val) (𝓝 0)) (𝓝 0) from tendsto_comap)).congr'
        (eq.mono fun _ he => he.symm)
  have nz : ∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0), A ≠ 0 → q A ≠ 0 := by
    filter_upwards [eq,(bernardi_actual_log W p.val d origin).2] with A heq hA hn
    rw [heq]
    obtain ⟨b,_,_,hb⟩ := hA hn
    intro hzero
    rw [hzero,BernardiAnalytic.zero_w,zero_mul] at hb
    exact neg_ne_zero.mpr one_ne_zero hb.symm
  obtain ⟨n,hn,all⟩ := bernardi_sigma_grid_formula ℚ p.val (bernardiActualPoint W p.val)
    (bernardiUpperLog l) (bernardiUpperLog_mul l) (bernardiUpperLog_exp p.val l hl)
    bernardiX h q (bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d)
    (by change algebraMap ℚ ℚ_[p.val] 0 = 0; exact map_zero _)
    (by change algebraMap ℚ ℚ_[p.val] 0 = 0; exact map_zero _) hh hq nz W.b₂ P
    (fun m hm i j => ⟨cm_point_free free i m hm, cm_point_sum_free free i j m hm⟩)
  intro k hk
  obtain ⟨m,hm,dv,batch⟩ := run (k*n) (Nat.mul_pos hk hn)
  refine ⟨m,hm,dvd_trans (dvd_mul_right k n) dv,?_⟩
  intro s t T F _ _ _ _ _ _ _ _
  let emb : ℚ_[p.val] →ₐ[ℚ] T :=
    { algebraMap ℚ_[p.val] T with commutes' := fun r => by simp }
  have marks := batch.independent
  simp only [rank63Frame] at marks
  rw [(project_bernardiGridFrame _ _ _ _ _ _ _ _).1] at marks
  have ind : AlgebraicIndependent ℚ (Sum.elim (Sum.elim (fun i => q (m • P i)) t)
      (fun z : PairIndex I => (m : ℚ_[p.val])^2 * heightPolar h (P z.val.1) (P z.val.2))) := by
    apply retained _ _ (bernardiGridMark (bernardiUpperLog l) bernardiX
      (bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R + C ((W.b₂ : ℚ_[p.val])/12)) ∘ q)
      q P m t) _ ((W.b₂ : ℚ)/12)
    · intro j
      simpa only [bernardiGridHeight_apply,map_pow,map_natCast,map_nsmul,nsmul_eq_mul] using!
        all m hm (dvd_trans (dvd_mul_left n k) dv) t j
    · simp only [map_nsmul,nsmul_eq_mul]
      exact marks
  exact (ind.map' (f := emb) emb.injective).extendScalars F

#print axioms rankStop63MarkedJointAt
end Q484.Height
