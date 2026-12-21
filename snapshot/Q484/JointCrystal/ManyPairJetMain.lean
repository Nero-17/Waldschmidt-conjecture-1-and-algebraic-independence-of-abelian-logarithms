import Q484.JointCrystal.ManyPairJetRank
import Q484.JointCrystal.ManyPairJetScale
namespace Q484.JointCrystal
open Q484.CompareFull Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open Q484.Smooth Q484.General Q484.Scales Q484.Stopping Q484.Upper Q484.Compression Module Filter
open scoped Classical NumberField
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

theorem manyPairJetMain {S : Type} [Fintype S] [DecidableEq S]
    {r b d l : ℕ} (h : Fin d ≃ Letter S) {e : Words S r} {v : Words S r → ℂ}
    {G : Set (Words S r → ℤ)} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ}
    (hb : 0 < b) (c : Words S r → ℚ) (E : ℕ)
    (hs : ∀ᶠ t in atTop, DenseSelectedAt e v G (2*r) l b (d^(2*r)) t (j t) (q t) (pool t)) :
    ∀ᶠ t in atTop,
    let F := stageSystem v G (d^(2*r)) (level b (d^(2*r))) (cutoff b) t (j t)
    let m := Q484.Main.sampledIndex F (pool t) (q t)
    ∀ {D : ℕ} (p : MvPolynomial (Empty ⊕ Slots S) ℚ) (a : ManyNode S D) (U : Frame ℂ),
    (∃ i, ((2:ℝ)^(m^4))⁻¹ < ‖manyPhysicalJet r U (manyGridValue p) a i‖) →
    equationSpace ℂ F ⊓ LinearMap.ker (rationalFunctional ℂ c) < equationSpace ℂ F →
    ∀ y : ManyNode S D → Words S r → ℂ, (∀ i, y i ∈ equationSpace ℂ F) →
    (∀ i, rationalFunctional ℂ c (y i) = 0) →
    (∀ i, ‖manyPhysicalJet r U (manyGridValue p) a i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
    let V := equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c)
    finrank ℚ V < finrank ℚ (equationSpace ℚ F) ∧
    ∃ n : ℕ, 0 < n ∧ n ≤ d^(2*r) ∧
    ∃ (A : Matrix (Words S r) (Fin n) ℤ) (R : Matrix (Fin n) (Words S r) ℤ),
      (∀ i l, |A i l| ≤ (2:ℤ)^Q484.Scales.count b t (j t)) ∧ R * A = 1 ∧
      Submodule.span ℤ (Set.range A.col) = rationalLattice V ∧
      ∀ {K I J : Type} [Field K] [NumberField K] {L : ℕ}
        (lift : S × Fin 5 ↪ MarkParam I J) (hL : L ≤ D+1) (x : MarkParam I J → Fin L)
        (ψ : K →+* ℂ),
        let i := streamDirectionSmallNode lift hL x
        let B := fun _ : Fin (2*r) => manyBoxBasis h U (fun s => U * manyNodeMatrix ℂ i s)
        let w := fun g => ψ (eval (fun j => gridNode K (x j)) ((streamDirectionGrid h lift r p a K).coeff g))
        (∀ t i j, ‖B t i j‖ ≤ (m:ℝ)^E) → (∀ g, ‖w g‖ ≤ (m:ℝ)^E) →
        ∃ u : Fin n → ℂ, (∀ l, ‖u l‖ ≤ (2:ℝ)^(m^2)) ∧
          ∀ g, ‖globalFullTransform B w g -
          ∑ l, (A (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h g) l : ℂ)*u l‖ ≤
            ((2:ℝ)^(m^4))⁻¹ := by
  filter_upwards [hs,manyPairJetRegisters hb c,manyPairJetScale hb hs (1+E*(2*r)+E)]
    with t sel ht hscale
  intro F m D p a U hne lt y hy hz near V
  obtain ⟨rank,n,hn,A,R,ha,hr,hspan,hmodel⟩ := ht (j t) F sel.rows p a U lt y hy hz near
  have hpos : 0 < n := by
    by_contra! hzero
    have hzero' : n = 0 := by omega
    letI : IsEmpty (Fin n) := ⟨fun i => Nat.not_lt_zero i.val (hzero' ▸ i.isLt)⟩
    obtain ⟨i,hi⟩ := hne
    obtain ⟨u,hu,_⟩ := hmodel i
    have hy0 : y i = 0 := by rw [← hu]; funext; simp
    exact hi.not_ge (by simpa only [hy0,sub_zero] using near i)
  obtain ⟨hp,hw,hd⟩ := manyPairJetRank h F c hpos rank hn
  refine ⟨rank,n,hp,hd,A,R,ha,hr,hspan,?_⟩
  intro K I J _ _ L lift hL x ψ i B w hB hw'
  obtain ⟨u,hu,he⟩ := hmodel i
  have hnorm := manyPairJetTransformNorm h hscale.1 B w (manyPhysicalJet r U (manyGridValue p) a i)
    (streamDirectionBox h lift r p a hL x ψ U) hB hw'
  refine ⟨u,manyPairJetCoordinate A R hr ha hw u _ ?_ hnorm hscale.2,he h lift hL x rfl ψ⟩
  rw [hu]
  exact near i
#print axioms manyPairJetMain
end Q484.JointCrystal
