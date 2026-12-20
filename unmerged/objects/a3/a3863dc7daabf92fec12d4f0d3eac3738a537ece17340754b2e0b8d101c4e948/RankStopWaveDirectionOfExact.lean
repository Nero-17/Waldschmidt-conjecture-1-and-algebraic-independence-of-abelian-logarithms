import Q484.HeightFull.RankStopWaveSectionExact
import Q484.HeightFull.RankStopWaveLogUnique
import Q484.SignedDirection.DirectionBatch
namespace Q484.HeightFull
open Q484.Signed Q484.Main Q484.Readout Q484.Stopping Q484.Criterion Q484.Scales
open Module PowerSeries Filter Topology Q484.Height Q484.Mixed Q484.Crystal Q484.HeightGrid
open scoped Classical TensorProduct
local instance directionExactPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
theorem rankStopWaveDirectionOfExact (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    (addition : rankAdditionSource)
    [Fintype (Col (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) (PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point)))))] [DecidableEq (Col (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) (PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point)))))]
    (base : Basis (Fin (finrank ℤ (W.map (Int.castRingHom ℚ)).Point)) ℤ ((W.map (Int.castRingHom ℚ)).Point ⧸ Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point))
    (points : Fin (finrank ℤ (W.map (Int.castRingHom ℚ)).Point) → (W.map (Int.castRingHom ℚ)).Point)
    (lifted : ∀ i, (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ (points i) = base i) :
    let P := fun i => points (finCongr (mordell_finrank (W.map (Int.castRingHom ℚ)).Point) i)
    letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
    ∀ (R : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) R)
      (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
      (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
      (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val]),
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) →
      NormalizedLog p.val (RingHom.id ℚ_[p.val]) l →
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      ∀ hh : BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
        (fun B => bernardiSum R₀ (q B))) h,
      (∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → k ∣ m →
        rank63ExactBatch (fun j : PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) => j.val.1) (fun j => j.val.2)
          (rank63Frame W p.val R₀ l q P m)) →
      ∀ {L : Type} [Field L] [CharZero L] (incl : ℚ_[p.val] →ₐ[ℚ] L),
        DirectionInjectiveActual (W.map (Int.castRingHom ℚ)) q incl hh base points lifted ∧
        DirectionLocalFull (W.map (Int.castRingHom ℚ)) base points lifted incl q hh := by
  letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  intro P R d q l h eq hl R₀ hh batch
  letI grp := rankStandardTopologyGroup W p rfl (addition W p hW)
  letI compact := rankStandardTopologyCompact W p hW
  letI sep := rankStandardTopology W p rfl
  have free : LinearIndependent ℤ P := by
    apply LinearIndependent.of_comp (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ
    have hp : (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ ∘ P = base ∘ finCongr (mordell_finrank (W.map (Int.castRingHom ℚ)).Point) :=
      funext fun i => lifted _
    rw [hp]
    exact base.linearIndependent.comp _ (finCongr (mordell_finrank (W.map (Int.castRingHom ℚ)).Point)).injective
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hlift⟩ := rankAnalyticLift W (fun _ => rfl) p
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
  obtain ⟨k,hk,indep⟩ := bernardi_project_batch ℚ p.val (bernardiActualPoint W p.val) l hl
    bernardiX h q (bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d)
    (by change algebraMap ℚ ℚ_[p.val] 0 = 0; exact map_zero _)
    (by change algebraMap ℚ ℚ_[p.val] 0 = 0; exact map_zero _) hh hq nz W.b₂ P
    (fun m hm i j => ⟨cm_point_free free i m hm, cm_point_sum_free free i j m hm⟩)
  obtain ⟨n,hn,all⟩ := batch
  obtain ⟨Ω,B,γ,hΩ,data⟩ := all (k*n) (Nat.mul_pos hk hn) (dvd_mul_left n k)
  have hU : Ω.adjugate.det ≠ 0 := by
    rw [twist_det Ω hΩ,twistTau]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let s := fun i => ((-2 * (bernardiX ((k*n) • P i) + (W.b₂ : ℚ)/12) /
    (2 * bernardiY ((k*n) • P i) + (W.a₁ : ℚ) * bernardiX ((k*n) • P i) + W.a₃) : ℚ) : ℚ_[p.val])
  have height := indep (k*n) (Nat.mul_pos hk hn) (dvd_mul_right k n) s Ω.adjugate (data.grids one_ne_zero hU)
  intro L _ _ incl
  have hi := directionEntries_of_actual_height P q h incl (mordellLog q incl)
    (mordellHeight hh incl) (mordellHeight_symm hh incl)
    (mordell_basis (W.map (Int.castRingHom ℚ)).Point base points lifted).choose
    (mordellLog_basis q incl base points lifted) (mordellHeight_basis hh incl base points lifted)
    (height.map' (f := incl) incl.injective)
  exact ⟨directionInjectiveActual _ q incl hh base points lifted hi,
    directionLocalFull _ base points lifted incl q hh hi⟩

#print axioms rankStopWaveDirectionOfExact
end Q484.HeightFull

