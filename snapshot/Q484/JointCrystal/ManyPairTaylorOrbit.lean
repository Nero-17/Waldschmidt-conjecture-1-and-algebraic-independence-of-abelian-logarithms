import Q484.JointCrystal.ManyPairTaylorScale
import Q484.JointCrystal.ManyPairJetRename
import Q484.CrystalFull.JetHeightManyExtension
import Q484.Katz.Entry77RecombineMass
namespace Q484.JointCrystal
open Q484.Scales Q484.CrystalFull Q484.Smooth MvPolynomial Filter
open scoped Classical
set_option maxHeartbeats 3500000

theorem manyPairTaylorOrbit {S σ K : Type} [Fintype S] [Fintype σ] [Field K] [NumberField K]
    (c : Option S × Fin 2 → σ) (A B : σ → Polynomial K) (u : K)
    {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) {α : ℝ} (ha : 0 < α) (s : ℕ) :
    ∀ᶠ r in atTop,
    let R := smoothR (seq r)
    let P₀ := precision α (seq r) (deg r)
    let T := P₀ * R ^ (s:ℝ)
    let M₀ := ⌈P₀ * R ^ ((s+1:ℕ):ℝ)⌉₊
    let degree := ((1+1) * (1+1+2) + 2) * (M₀+1)
    let bound := Real.exp (((↑(1+1:ℕ):ℝ) * (3 + Real.log 1) + 2) * M₀) * Real.exp (0 * P₀) + 2
    1 ≤ T ∧ ∀ D H b : ℕ, 0 < b → (D:ℝ) ≤ 2*T → (H:ℝ) ≤ 2*T → Real.log b ≤ 2*T →
    ∃ den : ℕ, 0 < den ∧ Real.log den ≤ M₀ ∧
    ∀ {L : Type} [Field L] [CharZero L] (j : K →+* L)
      (f : MvPolynomial ((Option S × Fin 2) × Fin 3) L),
      f.totalDegree ≤ D →
      C (b:L) * f ∈ jetIntegral _ (integralClosure ℤ L).toSubring →
      (∀ ψ : L →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map ψ f))) ≤ 2*T) →
      let q := rename (manyPairJetRename S)
        (jetManyTransport c (fun i => (A i).map j) (fun i => (B i).map j) f (j u) H)
      q.totalDegree ≤ degree ∧
      C (den:L) * q ∈ jetIntegral _ (integralClosure ℤ L).toSubring ∧
      (∀ ψ : L →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map ψ q))) ≤ M₀) ∧
      ∀ (ψ : L →+* ℂ) m, ‖ψ (q.coeff m)‖ ≤ bound := by
  obtain ⟨d,r₀,k,C₀,_,_,hc,h⟩ := jetManyTransport_extension_family c A B u
  filter_upwards [manyPairTaylorScale scale ha s k hc] with r hr
  intro R P₀ T M₀ degree bound
  refine ⟨hr.1,?_⟩
  intro D H b hb hD hH hlog
  obtain ⟨hn,hprice⟩ := hr.2 D H hD hH
  obtain ⟨hp,hl,all⟩ := h D H b hb
  refine ⟨_,hp,hl.trans ((add_le_add hlog le_rfl).trans hprice),?_⟩
  intro L _ _ j f hf hi hm q
  obtain ⟨hd,hint,hcost⟩ := all L j f hf hi
  have mass (ψ : L →+* ℂ) :
      Real.log (max 1 (simplexMass (MvPolynomial.map ψ q))) ≤ M₀ := by
    unfold q
    rw [map_rename]
    refine (Real.log_le_log (by positivity) (max_le_max_left 1
      (Q484.Katz.entry77RenameMass _ _))).trans ?_
    exact (hcost ψ).trans ((add_le_add (hm ψ) le_rfl).trans hprice)
  refine ⟨(manyPairJetRename_degree _).trans (hd.trans (hn.trans ?_)),?_,mass,?_⟩
  · exact (Nat.le_succ M₀).trans (Nat.le_mul_of_pos_left _ (by decide))
  · unfold q
    rw [← rename_C (manyPairJetRename S), ← map_mul]
    intro m
    rcases manyPairJetRename_coeff_cases
      (C ((r₀^(D+H*k) * (H.factorial*d^H*b) : ℕ):L) *
        jetManyTransport c (fun i => (A i).map j) (fun i => (B i).map j) f (j u) H) m with hz | ⟨n,hn'⟩
    · rw [hz]
      exact Subring.zero_mem _
    · rw [hn']
      exact hint n
  intro ψ m
  have hcoeff : ‖ψ (q.coeff m)‖ ≤ simplexMass (MvPolynomial.map ψ q) := by
    simpa only [Finset.sum_singleton,coeff_map] using simplexMass_partial (MvPolynomial.map ψ q) {m}
  refine hcoeff.trans ((le_max_right 1 _).trans ?_)
  refine ((Real.log_le_iff_le_exp (by positivity)).mp (mass ψ)).trans ?_
  unfold bound
  rw [zero_mul,Real.exp_zero,mul_one,Real.log_one]
  exact (Real.exp_le_exp.mpr (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) M₀])).trans
    (le_add_of_nonneg_right (by norm_num))
#print axioms manyPairTaylorOrbit
end Q484.JointCrystal
