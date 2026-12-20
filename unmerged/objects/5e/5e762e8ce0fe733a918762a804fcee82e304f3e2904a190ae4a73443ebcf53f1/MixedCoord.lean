import Q484.Local.DiscGridTransfer
import Q484.MixedFull.GridSectionJets

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
noncomputable section

variable {n dim l : ℕ} {T : Type}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))

def mixedBlock (j : Option (Fin dim)) : Fin n ↪ Fin l :=
  ⟨fun u => shiftBlock h j (e.symm (.inl u)),
    fun _ _ he => Sum.inl.inj (e.symm.injective ((shiftBlock h j).injective he))⟩

variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))

def mixedKeep (Y : Option (Fin dim) → E.ambientPoints F) : Prop :=
  ∀ j, (Y j).toMul.left (⊥ : PrimeSpectrum F) ∈ C.U

def mixedCoordinates (x : F) (Y : Option (Fin dim) → E.ambientPoints F) :
    Unit ⊕ (Option (Fin dim) × ρ) → (Fin l → ℕ) → F :=
  if hy : mixedKeep C Y then
    Sum.elim (fun _ => affineJet x (h.symm (.inl ())))
      (fun j => inflateJet (mixedBlock e h j.1) (sectionJet C D (Y j.1)
        (hy j.1) (C.coord j.2)))
  else 0

end
end Q484.ReceivingFull
