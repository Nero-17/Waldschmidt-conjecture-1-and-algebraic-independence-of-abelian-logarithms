import Q484.MixedFull.DeletedRows
import Q484.MixedFull.SampleTransport
import Q484.MixedFull.TrimTransport
namespace Q484.Mixed
open Q484.Local MvPolynomial
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false

theorem reindexBeforeLift {F I Y V Ω P : Type} [Field F] [NumberField F]
    [Fintype I] [Fintype Y] [DecidableEq I] [DecidableEq Y]
    (places : Finset P) (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (point : ∀ v, V → K v)
    (e : I ≃ Y) (π : P → Equiv.Perm Y) (raw : Ω → Matrix Y Y (MvPolynomial V F))
    (Z : Ω → Matrix Y Y F) (proj trim : Matrix Y Y F)
    (bad : ↥places → Ω → Finset Y) (deleted degree : ℕ) (H prec cost limit : ℝ)
    (hd : ∀ u i j, (raw u i j).totalDegree ≤ degree)
    (hbad : ∀ v u, (bad v u).card ≤ deleted)
    (hz : ∀ v u i j, ‖embed v ((Z u * proj) i j)‖ ≤ (2:ℝ)^H)
    (arch : ∀ u (σ : F →+* ℂ) i j d,
      ‖σ (((raw u * trim.map C : Matrix Y Y (MvPolynomial V F)) i j).coeff d)‖ ≤ (2:ℝ)^limit)
    (env : jointEnvelope (K := F) (fun z => ∃ u i j d,
      ((raw u * trim.map C : Matrix Y Y (MvPolynomial V F)) i j).coeff d = z) cost) :
    let sample := fun (v : ↥places) u => ((waveShear (π v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (eval (point v))
    (∀ v u i, i ∉ bad v u → ∀ j, ‖embed v (Z u i j) - sample v u i j‖ ≤ (2:ℝ)^(-40*prec)) →
    (∀ v u i j, ‖(sample v u * (waveShear (π v.val) trim).map (embed v)) i j‖ ≤ (2:ℝ)^H) →
    let perm := fun v => (e.trans (π v)).trans e.symm
    let raw' := fun u => (raw u).submatrix e e
    let Z' := fun u => (Z u).submatrix e e
    let proj' := proj.submatrix e e
    let trim' := trim.submatrix e e
    let sample' := fun (v : ↥places) u => ((waveShear (perm v.val) (raw' u)).map
      (MvPolynomial.map (embed v))).map (eval (point v))
    let corrected := fun s : ↥places × Ω =>
      waveShear (perm s.1.val) (raw' s.2) * (waveShear (perm s.1.val) trim').map C
    ∃ original : ∀ v, Ω → Matrix I I (K v),
    (∀ u, (Z u * proj).submatrix e e = Z' u * proj') ∧
    (∀ u i j, (raw' u i j).totalDegree ≤ degree) ∧
    (∀ v u, ((Z' u).map (embed v) - original v u).rank ≤ deleted) ∧
    (∀ v u i j, ‖embed v ((Z' u * proj') i j)‖ ≤ (2:ℝ)^H) ∧
    (∀ u (σ : F →+* ℂ) i j d,
      ‖σ (((raw' u * trim'.map C : Matrix I I (MvPolynomial V F)) i j).coeff d)‖ ≤ (2:ℝ)^limit) ∧
    (∀ v u i j, ‖(original v u - sample' v u) i j‖ ≤ (2:ℝ)^(-40*prec)) ∧
    (∀ v u i j, ‖(sample' v u * (waveShear (perm v.val) trim').map (embed v)) i j‖ ≤ (2:ℝ)^H) ∧
    jointEnvelope (K := F) (fun z => ∃ s i j d, (corrected s i j).coeff d = z) cost ∧
    (1-proj').rank = (1-proj).rank ∧ (1-trim').rank = (1-trim).rank := by
  intro sample ht hc perm raw' Z' proj' trim' sample' corrected
  choose orig hr he using fun v u => deleted_rows (embed v) (Z u) (sample v u)
    (bad v u) (show 0 ≤ (2:ℝ)^(-40*prec) by positivity) (ht v u)
  have hp (u) : (Z u * proj).submatrix e e = Z' u * proj' := by
    unfold Z' proj'
    rw [Matrix.submatrix_mul_equiv]
  have rank (T : Matrix Y Y F) : (1-T.submatrix e e).rank = (1-T).rank := by
    have h : 1 - T.submatrix e e = (1-T).submatrix e e := by
      apply Matrix.ext
      intro i j
      simp [Matrix.one_apply]
    rw [h, Matrix.rank_submatrix]
  refine ⟨fun v u => (orig v u).submatrix e e,hp,fun u i j => hd u (e i) (e j),?_,?_,
    trimReindex_arch e raw trim arch,?_,?_,trimTransportReindex places perm e raw trim env,
    rank proj,rank trim⟩
  · intro v u
    exact (Matrix.rank_submatrix_le ((Z u).map (embed v) - orig v u) e e).trans
      ((hr v u).trans (hbad v u))
  · intro v u i j
    rw [← hp]
    exact hz v u (e i) (e j)
  · intro v u i j
    have hs : sample' v u = (sample v u).submatrix e e :=
      sampleTransport e (π v.val) (raw u) (embed v) (point v)
    rw [hs]
    exact he v u (e i) (e j)
  · intro v u i j
    have hs : sample' v u * (waveShear (perm v.val) trim').map (embed v) =
        (sample v u * (waveShear (π v.val) trim).map (embed v)).submatrix e e :=
      sampleTransport_mul e (π v.val) (raw u) trim (embed v) (point v)
    rw [hs]
    exact hc v u (e i) (e j)

#print axioms reindexBeforeLift
end Q484.Mixed

