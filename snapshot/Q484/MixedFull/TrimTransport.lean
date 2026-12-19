import Q484.Local.WaveShear
import Q484.AddChange.LetterSum

namespace Q484.Mixed
open Q484.Local MvPolynomial
variable {I Y P Ω Vars F : Type} [Field F] [NumberField F] [Fintype I] [Fintype Y]
    {cost : ℝ}

theorem trimTransport (places : Finset P) (perm : P → Equiv.Perm I)
    (raw : Ω → Matrix I I (MvPolynomial Vars F)) (trim : Matrix I I F)
    (h : jointEnvelope (K := F) (fun z => ∃ u i j d,
      ((raw u * trim.map C : Matrix I I (MvPolynomial Vars F)) i j).coeff d = z) cost) :
    let corrected : ↥places × Ω → Matrix I I (MvPolynomial Vars F) := fun s =>
      waveShear (perm s.1.val) (raw s.2) * (waveShear (perm s.1.val) trim).map C
    jointEnvelope (K := F) (fun z => ∃ s i j d, (corrected s i j).coeff d = z) cost := by
  intro corrected
  refine h.mono ?_ le_rfl
  rintro z ⟨s,i,j,d,rfl⟩
  refine ⟨s.2,perm s.1.val i,perm s.1.val j,d,?_⟩
  exact congrArg (fun X : Matrix I I (MvPolynomial Vars F) => (X i j).coeff d)
    (waveShear_polynomial (perm s.1.val) (raw s.2) trim).symm

theorem trimReindex_mul (e : I ≃ Y) (raw : Matrix Y Y (MvPolynomial Vars F))
    (trim : Matrix Y Y F) :
    raw.submatrix e e * (trim.submatrix e e).map C =
      (raw * trim.map C : Matrix Y Y (MvPolynomial Vars F)).submatrix e e := by
  apply Matrix.ext
  intro i j
  exact Equiv.sum_comp e (fun a => raw (e i) a * C (trim a (e j)))

theorem trimReindex (e : I ≃ Y) (raw : Ω → Matrix Y Y (MvPolynomial Vars F))
    (trim : Matrix Y Y F)
    (h : jointEnvelope (K := F) (fun z => ∃ u i j d,
      ((raw u * trim.map C : Matrix Y Y (MvPolynomial Vars F)) i j).coeff d = z) cost) :
    jointEnvelope (K := F) (fun z => ∃ u i j d,
      (((raw u).submatrix e e * (trim.submatrix e e).map C :
        Matrix I I (MvPolynomial Vars F)) i j).coeff d = z) cost := by
  refine h.mono ?_ le_rfl
  rintro z ⟨u,i,j,d,rfl⟩
  exact ⟨u,e i,e j,d,congrArg (fun X : Matrix I I (MvPolynomial Vars F) => (X i j).coeff d)
    (trimReindex_mul e (raw u) trim).symm⟩

theorem trimTransportReindex (places : Finset P) (perm : P → Equiv.Perm I)
    (e : I ≃ Y) (raw : Ω → Matrix Y Y (MvPolynomial Vars F)) (trim : Matrix Y Y F)
    (h : jointEnvelope (K := F) (fun z => ∃ u i j d,
      ((raw u * trim.map C : Matrix Y Y (MvPolynomial Vars F)) i j).coeff d = z) cost) :
    let corrected : ↥places × Ω → Matrix I I (MvPolynomial Vars F) := fun s =>
      waveShear (perm s.1.val) ((raw s.2).submatrix e e) *
        (waveShear (perm s.1.val) (trim.submatrix e e)).map C
    jointEnvelope (K := F) (fun z => ∃ s i j d, (corrected s i j).coeff d = z) cost :=
  trimTransport places perm (fun u => (raw u).submatrix e e) (trim.submatrix e e)
    (trimReindex e raw trim h)

theorem trimReindex_arch (e : I ≃ Y) (raw : Ω → Matrix Y Y (MvPolynomial Vars F))
    (trim : Matrix Y Y F)
    (h : ∀ u (σ : F →+* ℂ) i j d,
      ‖σ (((raw u * trim.map C : Matrix Y Y (MvPolynomial Vars F)) i j).coeff d)‖ ≤ cost) :
    ∀ u (σ : F →+* ℂ) i j d, ‖σ ((((raw u).submatrix e e * (trim.submatrix e e).map C :
      Matrix I I (MvPolynomial Vars F)) i j).coeff d)‖ ≤ cost := by
  intro u σ i j d
  rw [trimReindex_mul]
  exact h u σ (e i) (e j) d

end Q484.Mixed
