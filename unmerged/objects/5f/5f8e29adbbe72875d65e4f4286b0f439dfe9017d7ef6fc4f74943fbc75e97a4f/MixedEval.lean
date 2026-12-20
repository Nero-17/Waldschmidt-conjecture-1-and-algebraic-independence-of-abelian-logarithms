import Q484.ReceivingFull.MixedCoord
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
noncomputable section

variable {n dim l : ℕ} {T : Type}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))


variable {K F L : Type} [Field K] [Field F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (ψ : F →+* L) (q : MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (x : F) (Y : Option (Fin dim) → E.ambientPoints F)

theorem mixed_eval (hy : mixedKeep C Y) (w : Fin l → L)
    (z : Unit ⊕ (Option (Fin dim) × ρ) → L)
    (hz : z (.inl ()) = ψ x + w (h.symm (.inl ())))
    (hs : ∀ j t, HasSum (fun k => ψ (sectionJet C D (Y j)
      (hy j) (C.coord t) k) * ∏ a, w (mixedBlock e h j a) ^ k a) (z (.inr (j,t)))) :
    HasSum (fun k => ψ (letterCoeff q (mixedCoordinates e h C D x Y) k) * ∏ a, w a ^ k a)
      (eval z (MvPolynomial.map ψ q)) := by
  apply discCoeff_hasSum
  intro u
  rw [mixedCoordinates, dif_pos hy]
  rcases u with ⟨⟩ | ⟨j,t⟩
  · rw [hz]
    exact discAffine_hasSum _ _ _ _
  · exact discInflate_hasSum ψ (mixedBlock e h j) _ w (hs j t)

#print axioms mixed_eval
end
end Q484.ReceivingFull
