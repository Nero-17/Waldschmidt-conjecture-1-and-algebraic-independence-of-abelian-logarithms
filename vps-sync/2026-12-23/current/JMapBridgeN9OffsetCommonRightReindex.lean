import JMapSevenN9ReceivingExponentialRows
import JMapSevenU8NormalizedCommonCost
import Q484.MixedFull.MarkGrid
import Q484.Local.WholeRank
open Filter Topology

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical Fin.CommRing NumberField
namespace Q484.Local
open Q484.Geometry Q484.Division Q484.Readout Q484.U3Common Q484.OneEquation Q484.Mixed
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
open Module
-- N9Permute 在 TeX 1000–1002 调用 n9OffsetCommonRightReindex。
-- 父卡须用 N9Parameter 识别 raw、原删行及 idx，提供共同坏行与高度预算，
-- 再代入真实 original、sample 和 lift，补范数及首项秩估计。
variable {n N : ℕ} [NeZero N]
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
variable {G D S : Type} [Fintype G] [Fintype D]
  {t : G → ℕ}
theorem n9OffsetCommonRightReindex [NumberField K] [Algebra K ℂ]
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] (R : E.points) (per : Periods E R n)
    (L : IntermediateField K Ω) [NumberField L] (reps : Finset (L →ₐ[ℚ] ℂ))
    (ρ₀ : ↥reps)
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (rows : ∀ i : ↥reps, U10PeriodRow E Ω R per N L i.val (Q i) (a i))
    (rel : ∀ i j, GridRelabel (Q i) (Q j) (a i) (a j))
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (hM : A.MilneFiniteFlat) (hN : ¬ p ∣ N)
    [DecidableEq G] [DecidableEq D] (fw : fullBallApproximation L)
    (T c : ℕ) (hT : 1 ≤ T) (ht : ∀ g, t g ≤ T)
    (idx : (FullGrid (Fin n) N) ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) L)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (H : ℝ) (hh : 0 ≤ H)
    (hrow : ∀ g i, groupRankHeight (F := L)
      (fun z => ∃ u k r, raw u g (i,k) (i,r) = z) H)
    (b : FinitePlace L → ℝ) (archCost : InfinitePlace L → ℝ)
    (bad : ∀ g, FinitePlace L → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace L → Finset (Fin (t g)))
    (hc : ∀ g l, (bad g l).card ≤ c) (hc' : ∀ g l, (bad' g l).card ≤ c)
    (reg : ∀ g (l : FinitePlace L) u i, i ∉ bad g l → ∀ k r,
      max 1 (groupRankAbs l (raw u g (i,k) (i,r))) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ g (l : InfinitePlace L) u i, i ∉ bad' g l → ∀ k r,
      max 1 ‖l.embedding (raw u g (i,k) (i,r))‖ ≤ (2 : ℝ) ^ archCost l)
    (H₀ : ℝ) (hb : ∀ v, 0 ≤ b v) (ha : ∀ v, 0 ≤ archCost v)
    (total : ∀ s : Finset (FinitePlace L),
      (∑ v ∈ s, groupRankDegree v / finrank ℚ L * b v) +
        (∑ v : InfinitePlace L, (v.mult : ℝ) / finrank ℚ L * archCost v) ≤ H₀) :
    let cost := ⌈(T : ℝ) * H + Real.logb 2 ((finrank ℚ L : ℝ) * Q484.Division.rootDiscr L)⌉₊ + 1
    let M := fun s => sumGrid idx (raw s)
    let budget := ∑ _g : G, c * Fintype.card D
    ∃ C : Matrix (FullGrid (Fin n) N) (FullGrid (Fin n) N) L, (1 - C).rank ≤ budget ∧
      groupRankHeight (F := L) (fun z => ∃ π : Equiv.Perm (FullGrid (Fin n) N), ∃ s i j,
        (waveShear π (M s) * waveShear π C) i j = z)
        (H₀ + cost + c * Real.logb 2 T.factorial + ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * T)) ∧
      (∀ (π : Equiv.Perm (FullGrid (Fin n) N)) (v : FinitePlace L) s i j,
        groupRankAbs v ((waveShear π (M s) * waveShear π C) i j) ≤
        (2 : ℝ) ^ (b v + cost + c * Real.logb 2 T.factorial)) ∧
      ∀ u : ↥(receivingPlaces L v₀),
    let v := (receivingIndex L v₀).symm u
    let B := receiveField L p v₀ v
    letI : Algebra K B := ((algebraMap L B).comp (algebraMap K L)).toAlgebra
    let σ : L →ₐ[K] B := { algebraMap L B with commutes' := fun _ => rfl }
    let r := receivingPoints E σ
    let R_B := restrictPoints E.total (fieldPointArrow K B) R
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace B V]
      (exp : V → E.ambientPoints B), exp 0 = 0 →
      (∀ᶠ w in 𝓝 (0 : V × V), exp (w.1 + w.2) = exp w.1 + exp w.2) →
      ∀ W : Set V, W ∈ 𝓝 0 →
      ∃ U : Set V, IsOpen U ∧ 0 ∈ U ∧ U ⊆ W ∧
      ∀ x ∈ U, exp x = R_B →
        let z := exp ((N : B)⁻¹ • x)
        ∃ d : ↥reps → (Fin n → ZMod N),
          (∀ ρ, r (Q ρ) - r (a ρ (d ρ)) = z) ∧
          (∀ e : ↥reps → (Fin n → ZMod N), (∀ ρ, r (Q ρ) - r (a ρ (e ρ)) = z) → e = d) ∧
          let π := (markGrid (d ρ₀)).toEquiv
          (∀ q : (FullGrid (Fin n) N), π q = (q.1, q.2.1 + q.1.val • d ρ₀, q.2.2) ∧
            r (q.1.val • Q ρ₀ + a ρ₀ q.2.1) =
              r (a ρ₀ (π q).2.1) + exp (((q.1.val : B) / (N : B)) • x)) ∧
          (∀ s, waveShear π (M s) * waveShear π C = waveShear π (M s * C)) ∧
          (∀ (f : Finset S) (y : S → L),
            let loss := (∑ s ∈ f, y s • M s) - ∑ s ∈ f, y s • (M s * C)
            ((∑ s ∈ f, y s • waveShear π (M s)) -
              ∑ s ∈ f, y s • (waveShear π (M s) * waveShear π C)).rank = loss.rank ∧
            loss.rank ≤ budget) ∧
          ∀ (lift : Matrix (FullGrid (Fin n) N) (FullGrid (Fin n) N) L) (original sample : Matrix (FullGrid (Fin n) N) (FullGrid (Fin n) N) B),
            (lift.map σ.toRingHom - original + sample * (1 - (waveShear π C).map σ.toRingHom)).rank ≤
              (lift.map σ.toRingHom - original).rank + budget := by
  intro cost M budget
  obtain ⟨C,_,_,_,hcorr,hheight,hfinite,hloss⟩ :=
    u8NormalizedCommonCost fw T c hT ht idx raw block H hh hrow b archCost bad bad' hc hc' reg reg'
      H₀ hb ha total
  refine ⟨C,hcorr,?_,?_,?_⟩
  · obtain ⟨bf,ba,hnf,hna,hf,ha',htot⟩ := hheight
    refine ⟨bf,ba,hnf,hna,?_,?_,htot⟩
    · rintro v z ⟨π,s,i,j,h⟩
      rw [waveShear_mul] at h
      exact hf v z ⟨s,π i,π j,h⟩
    · rintro v z ⟨π,s,i,j,h⟩
      rw [waveShear_mul] at h
      exact ha' v z ⟨s,π i,π j,h⟩
  · intro π v s i j
    rw [waveShear_mul]
    exact hfinite v s (π i) (π j)
  intro u v B σ r R_B
  letI : Algebra K B := ((algebraMap L B).comp (algebraMap K L)).toAlgebra
  intro V inst spaceV exp h0 hadd W hw
  obtain ⟨U,ho,hz,hs,hit⟩ :=
    n9ReceivingExponentialRows E Ω R per L reps Q a rows rel p v₀ u hM hN V exp h0 hadd W hw
  refine ⟨U,ho,hz,hs,?_⟩
  intro x hx he z
  obtain ⟨_,_,_,_,⟨d,hd,hu⟩,_,hrows⟩ := hit x hx he
  refine ⟨d,hd,hu,?_⟩
  intro π
  refine ⟨?_,fun s => waveShear_mul π (M s) C,?_,?_⟩
  · intro q
    have hπ : π q = (q.1, q.2.1 + q.1.val • d ρ₀, q.2.2) := markGrid_apply _ _
    refine ⟨hπ,?_⟩
    rw [hπ]
    exact ((hrows d hd).2.2 ρ₀ q.1.val).2.2.1 q.2.1
  · intro f y loss
    refine ⟨?_,hloss f y⟩
    have e : (∑ s ∈ f, y s • waveShear π (M s)) -
        (∑ s ∈ f, y s • (waveShear π (M s) * waveShear π C)) =
        loss.submatrix π π := by
      simp only [waveShear_mul]
      ext i j
      simp only [loss, waveShear, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.sum_apply, Matrix.smul_apply]
    rw [e, Matrix.rank_submatrix]
  · intro lift original sample
    exact (whole_error_rank σ.toRingHom π lift C original sample).trans
      (Nat.add_le_add le_rfl hcorr)
#print axioms n9OffsetCommonRightReindex
end
end Q484.Local
