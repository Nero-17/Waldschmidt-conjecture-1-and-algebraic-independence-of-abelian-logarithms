import Q484.MixedSlots.ThreeGridReceiveDetN6

namespace Q484.Crystal.NeroFirstCopy
noncomputable section
open Classical MvPolynomial
variable {I J K ι : Type} [Fintype I] [Fintype J] [Field K] {d : ℕ}
    (e : Coord I J ≃ Fin d) (G : Label I J → Matrix (Fin 2) (Fin 2) (MvPolynomial ι K))

def receivePolynomial : Matrix (Fin d) (Fin d) (MvPolynomial ι K) :=
  Matrix.of fun a b => match e.symm a, e.symm b with
    | .inl _, .inl _ => 1
    | .inr (l,i), .inr (m,j) => if l = m then G m i j else 0
    | _, _ => 0

theorem receivePolynomial_map {L : Type} [Field L] (ψ : MvPolynomial ι K →+* L) :
    (receivePolynomial e G).map ψ = receiveMatrix e 1 (fun l => (G l).map ψ) := by
  ext a b
  simp only [Matrix.map_apply, receivePolynomial, receiveMatrix, Matrix.of_apply]
  rcases e.symm a with u | ⟨l,i⟩ <;> rcases e.symm b with v | ⟨m,j⟩ <;>
    simp [apply_ite ψ]

theorem receivePolynomial_det {L : Type} [Field L] (ψ : MvPolynomial ι K →+* L)
    (hG : ∀ l, (G l).det = 1) :
    ((receivePolynomial e G).map ψ).det = 1 := by
  rw [receivePolynomial_map]
  apply receiveMatrix_det_one
  intro l
  exact (ψ.map_det (G l)).symm.trans (by rw [hG, map_one])

theorem receivePolynomial_both {L : Type} [Field L] [Algebra K ℂ] (τ : K →+* L) (Γ : ι → L)
    (hG : ∀ l, (G l).det = 1) :
    ((receivePolynomial e G).map (eval₂Hom τ Γ)).det = 1 ∧
    ∀ z : ι → ℂ, ((receivePolynomial e G).map (eval₂Hom (algebraMap K ℂ) z)).det = 1 :=
  ⟨receivePolynomial_det e G _ hG, fun _ => receivePolynomial_det e G _ hG⟩

#print axioms receivePolynomial_both
end
end Q484.Crystal.NeroFirstCopy
