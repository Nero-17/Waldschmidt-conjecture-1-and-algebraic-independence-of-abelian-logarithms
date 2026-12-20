import Q484.MixedSlots.ThreeGridReceiveShearsN6
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
theorem threeGridPlaceShearsN6 {I J : Type} [Fintype I] [Fintype J] {d : ℕ}
    (e : Coord I J ≃ Fin d) {F E : Type} [Field F] [Field E] (u : F →+* E)
    (A B : Label I J → Matrix (Fin 2) (Fin 2) E)
    (det : ∀ i, (A i).det = (B i).det) (nz : ∀ i, (A i).det ≠ 0) :
    ∃ Γ : Label I J × Fin 5 → E,
      (∀ i, fiveShears (fun j => Γ (i,j)) = (A i)⁻¹ * B i) ∧
      ∀ {L : Type} [Field L] (ρ : E →+* L),
        (receivePolynomial e (receiveShears F)).map
          (eval₂Hom (ρ.comp u) (fun j => ρ (Γ j))) =
        (receiveMatrix e 1 (fun i => (A i)⁻¹ * B i)).map ρ := by
  have hd (i) : ((A i)⁻¹ * B i).det = 1 := by
    rw [Matrix.det_mul,Matrix.det_nonsing_inv,← det i,Ring.inverse_mul_cancel _ (isUnit_iff_ne_zero.mpr (nz i))]
  choose z hz using fun i => fiveShears_surj _ (hd i)
  let Γ := fun j : Label I J × Fin 5 => z j.1 j.2
  refine ⟨Γ,hz,?_⟩
  intro L _ ρ
  have eq : (eval₂Hom (ρ.comp u) (fun j => ρ (Γ j))) =
      ρ.comp (eval₂Hom u Γ) := by ext <;> simp
  rw [eq]
  have base := receiveShears_map F e u Γ
  change _ = receiveMatrix e 1 (fun i => fiveShears (z i)) at base
  simp only [hz] at base
  rw [← base]
  rfl
#print axioms threeGridPlaceShearsN6
end Q484.Crystal.NeroFirstCopy

