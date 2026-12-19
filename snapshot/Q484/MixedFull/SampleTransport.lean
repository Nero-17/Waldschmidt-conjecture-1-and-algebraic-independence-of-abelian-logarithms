import Q484.Local.WaveShear

namespace Q484.Mixed
open Q484.Local

variable {I Y Vars F L : Type} [CommSemiring F] [CommSemiring L]
    (e : I ≃ Y) (P : Equiv.Perm Y) (raw : Matrix Y Y (MvPolynomial Vars F))
    (trim : Matrix Y Y F) (embed : F →+* L) (point : Vars → L)

theorem sampleTransport :
    ((waveShear ((e.trans P).trans e.symm) (raw.submatrix e e)).map
      (MvPolynomial.map embed)).map (MvPolynomial.eval point) =
    (((waveShear P raw).map (MvPolynomial.map embed)).map
      (MvPolynomial.eval point)).submatrix e e := by
  apply Matrix.ext
  intro i j
  simp [waveShear]

theorem sampleTransport_mul [Fintype I] [Fintype Y] :
    ((waveShear ((e.trans P).trans e.symm) (raw.submatrix e e)).map
      (MvPolynomial.map embed)).map (MvPolynomial.eval point) *
      (waveShear ((e.trans P).trans e.symm) (trim.submatrix e e)).map embed =
    ((((waveShear P raw).map (MvPolynomial.map embed)).map (MvPolynomial.eval point)) *
      (waveShear P trim).map embed).submatrix e e := by
  have ht : (waveShear ((e.trans P).trans e.symm) (trim.submatrix e e)).map embed =
      ((waveShear P trim).map embed).submatrix e e := by
    apply Matrix.ext
    intro i j
    simp [waveShear]
  rw [sampleTransport, ht, Matrix.submatrix_mul_equiv]

end Q484.Mixed
