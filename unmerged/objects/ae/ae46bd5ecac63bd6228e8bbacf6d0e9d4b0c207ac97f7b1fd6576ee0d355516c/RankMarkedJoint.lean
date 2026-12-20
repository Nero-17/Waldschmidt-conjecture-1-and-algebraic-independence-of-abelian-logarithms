import Q484.HeightFull.MarkProjectSigma

namespace Q484.Height
open Filter Topology PowerSeries Q484.Signed Q484.Mixed Q484.Crystal Q484.HeightGrid

section
variable {I : Type} [LinearOrder I]
variable {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
  [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]

theorem joint_of_pair_marks
    (q t : I → K) (g : PairIndex I → K) (h : Sym2 I → K)
    (a b : F) (ha : a ≠ 0)
    (formula : ∀ p : PairIndex I, algebraMap F K (a^2) * h (pairIndexEquiv I p) =
      g p - t p.val.1 * (algebraMap F K a * q p.val.2) -
      algebraMap F K b * (algebraMap F K a * q p.val.1) * (algebraMap F K a * q p.val.2))
    (hm : AlgebraicIndependent F (Sum.elim
      (fun p : I × Fin 2 => if p.2 = 0 then algebraMap F K a * q p.1 else t p.1) g)) :
    AlgebraicIndependent F (Sum.elim q h) := by
  let e := (pairIndexEquiv I).symm
  let f : (I ⊕ I) ⊕ Sym2 I → MarkIndex I (PairIndex I) :=
    Sum.elim (Sum.elim (fun k => Sum.inl (k,0)) (fun k => Sum.inl (k,1)))
      (fun p => Sum.inr (e p))
  have hf : Function.Injective f := by
    rintro ((i | i) | i) ((j | j) | j) <;> simp [f]
  apply unscale_joint q h a ha
  refine fine_joint _ t (g ∘ e) _ (fun z => (e z).val.1) (fun z => (e z).val.2) b ?_ ?_
  · intro z
    simpa only [e, Equiv.apply_symm_apply, Function.comp_apply] using formula (e z)
  · have he : Sum.elim
        (fun p : I × Fin 2 => if p.2 = 0 then algebraMap F K a * q p.1 else t p.1) g ∘ f =
        Sum.elim (Sum.elim (fun k => algebraMap F K a * q k) t) (g ∘ e) := by
      funext z
      rcases z with (k | k) | k <;> simp [f]
    rw [← he]
    exact hm.comp f hf

end

variable {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M]
    {K I : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [LinearOrder I]

/- One multiple serves all choices of geometric parameters and all tests.
The auxiliary zeta values use the original chart, while the sigma ratio uses
the translated series. -/
set_option maxHeartbeats 2500000 in
theorem bernardi_project_independent (F : Type) [Field F] [CharZero F] [Algebra F K]
    [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (loc : G →+ M) (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p (RingHom.id K) g)
    (x : G → ℚ) (h : G → K) (q : G →+ K)
    {W : WeierstrassCurve K} {R : PowerSeries K} (chart : SigmaFormalChart W R)
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (hh : BernardiNormalized (bernardiHeight (bernardiUpperLog g) x (fun A => bernardiSum R (q A))) h)
    (hq : Tendsto q (comap loc (𝓝 0)) (𝓝 0))
    (nz : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 → q A ≠ 0)
    (b₂ : ℤ) (P : I → G)
    (nt : ∀ m : ℕ, 0 < m → ∀ i j, m • P i ≠ 0 ∧ m • (P i + P j) ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m → n ∣ m → ∀ (s : I → K),
      let chi := fun i => cmZeta W R ((m : K) * q (P i))
      let z := bernardiGridFrame g (bernardiSum (R + C ((b₂ : K)/12))) x q P m chi s
      AlgebraicIndependent F (projectMarks z) →
        AlgebraicIndependent F (Sum.elim (fun i => q (P i)) (bernardiGridHeight h P)) := by
  obtain ⟨n,hn,all⟩ := bernardi_sigma_grid_formula F p loc (bernardiUpperLog g)
    (bernardiUpperLog_mul g) (bernardiUpperLog_exp p g hg) x h q chart h1 h3 hh hq nz b₂ P nt
  refine ⟨n,hn,?_⟩
  intro m hm hd s chi z levels
  let S := bernardiSum (R + C ((b₂ : K)/12))
  let t := fun i => chi i - 1 / s i
  change AlgebraicIndependent F (projectMarks (bernardiGridFrame g S x q P m chi s)) at levels
  rw [(project_bernardiGridFrame g S x q P m chi s).1] at levels
  apply joint_of_pair_marks (fun i => q (P i)) t (bernardiGridMark (bernardiUpperLog g) x (S ∘ q) q P m t)
    (bernardiGridHeight h P) (m : F) ((b₂ : F)/12) (Nat.cast_ne_zero.mpr hm.ne') (all m hm hd t)
  simpa only [map_natCast] using levels

end Q484.Height



#print axioms Q484.Height.bernardi_project_independent

