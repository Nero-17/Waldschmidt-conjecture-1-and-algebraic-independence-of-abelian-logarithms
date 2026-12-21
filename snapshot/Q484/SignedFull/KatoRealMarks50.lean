import Q484.SignedFull.KatoStrictNonzero47
namespace Q484.Signed
open Q484.Mixed Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem katoRealMarks50 (K : Type) [Field K] [NumberField K]
    {L : Type} [Field L] [CharZero L] [Algebra K L]
    {p : ℕ} [Fact p.Prime]
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (incl : ℚ_[p] →ₐ[ℚ] L) (q : Wq.Point →+ ℚ_[p])
    {height localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (hi : AlgebraicIndependent ℚ (directionEntries (mordellLog q incl) (mordellHeight hhgt incl)
      (mordellHeight_symm hhgt incl) (mordell_basis Wq.Point base points lifted).choose)) :
    ∃ (Q : Fin (finrank ℚ MW) → L) (Hgt : Sym2 (Fin (finrank ℚ MW)) → L),
      AlgebraicIndependent K (Sum.elim Q Hgt) ∧
      Q = (fun i => mordellLog q incl ((mordell_basis Wq.Point base points lifted).choose i)) ∧
      ∀ i j, Hgt s(i,j) = mordellHeight hhgt incl
        ((mordell_basis Wq.Point base points lifted).choose i)
        ((mordell_basis Wq.Point base points lifted).choose j) := by
  let marks := directionEntries (mordellLog q incl) (mordellHeight hhgt incl)
    (mordellHeight_symm hhgt incl) (mordell_basis Wq.Point base points lifted).choose
  refine ⟨fun i => marks (.inl i), fun ij => marks (.inr ij), ?_, rfl, ?_⟩
  · have same : Sum.elim (fun i => marks (.inl i)) (fun ij => marks (.inr ij)) = marks := by
      funext i
      cases i <;> rfl
    rw [same]
    exact hi.extendScalars K
  · intro i j
    rfl

#print axioms katoRealMarks50
end Q484.Signed
