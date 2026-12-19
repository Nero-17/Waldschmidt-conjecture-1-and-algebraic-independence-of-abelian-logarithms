import Q484.MixedFull.MixedGridPolynomial
import Q484.PositiveSection.ZeroOtherGridJet

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.ReceivingFull Q484.Readout Q484.Geometry Q484.Local Q484.PositiveSection MvPolynomial
noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

variable {n dim l : ℕ} {T : Type} (e : Fin dim ≃ Fin n ⊕ T)
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    {ρ K F : Type} [Field K] [Field F] [Algebra K F]

def mixedOtherW (P : Fin n → ρ → MvPolynomial ρ K) (t : Fin l) :
    Unit ⊕ (Option (Fin dim) × ρ) → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) K
  | .inl _ => if t = h.symm (.inl ()) then 1 else 0
  | .inr (a,j) => Function.extend (mixedBlock e h a)
      (fun u => rename (fun v => Sum.inr (a,v)) (P u j)) 0 t

variable [Fintype ρ] {A : AbelianVariety K} {E : VectorExtension A}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)

def mixedTuple (x : F) (Y : Option (Fin dim) → E.ambientPoints F) (hy : mixedKeep C Y) :
    Unit ⊕ (Option (Fin dim) × ρ) → F :=
  Sum.elim (fun _ => x) (fun j =>
    sectionValue C.U (C.coord j.2) (Y j.1).toMul.left (hy j.1))

theorem mixedCoordJet [CharZero F] :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (P : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (P a j) = D a (C.coord j)) →
    ∀ (x : F) (Y : Option (Fin dim) → E.ambientPoints F) (hy : mixedKeep C Y) j,
      algebraicJet (fun t => zeroWordD
        (fun a b => MvPolynomial.map (algebraMap K F) (mixedOtherW e h P a b)) t)
        (aeval (mixedTuple C x Y hy)) (X j) =
      mixedCoordinates e h C (fun i => D i) x Y j := by
  let _ := (sectionConstants C).toAlgebra
  intro D P hp x Y hy j
  let W := fun a b => MvPolynomial.map (algebraMap K F) (mixedOtherW e h P a b)
  rw [mixedCoordinates, dif_pos hy]
  rcases j with ⟨⟩ | ⟨a,j⟩
  · exact zeroDerivUnit W (mixedTuple C x Y hy) (h.symm (.inl ())) (.inl ())
      (by intro t; simp [W,mixedOtherW,apply_ite])
  · refine zeroOtherCoordJet (mixedBlock e h a) (fun v => Sum.inr (a,v)) W
      (mixedTuple C x Y hy) C.coord D P (sectionRing C (Y a).toMul (hy a))
      (sectionRing_constants C (Y a).toMul (hy a)) hp (fun _ => rfl) ?_ ?_ j
    · intro t v
      simp only [W,mixedOtherW,(mixedBlock e h a).injective.extend_apply]
    · intro t ht v
      simp only [W,mixedOtherW,Function.extend_apply' _ _ _ ht,Pi.zero_apply,map_zero]

end
end Q484.Mixed
