import Q484.SignedFull.SinglePaidNormalized31
import Q484.SignedFull.SinglePaidRoots30

namespace Q484.CompareFull.Split
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.Crystal Q484.Readout
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra L F]
    {N d : ℕ} [NeZero N]
local notation "Y" => Multiplicative (Fin d → ZMod N)

theorem singlePaidRootFamily32 (τ : F →ₐ[ℚ] ℂ)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (ζ : F) (χ : Y → Y →* Fˣ) (changeRoot : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N))
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (hv : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (hz : ((root ((changeRoot τ).symm 1)).val.toMul : F) = ζ)
    (hr : ∀ (σ : F →ₐ[ℚ] ℂ) t, σ ((root t).val.toMul : F) =
      Complex.exp ((↑(changeRoot σ t).val : ℂ) * (2 * Real.pi * Complex.I / (N:ℂ)))) :
    ∃ (z : (F →ₐ[ℚ] ℂ) → F) (c : (F →ₐ[ℚ] ℂ) → Y → Y →* Fˣ),
      z τ = ζ ∧ c τ = χ ∧
      (∀ σ : F →ₐ[ℚ] ℂ, σ (z σ) = ZMod.stdAddChar (1 : ZMod N) ∧
        z σ ^ N = 1 ∧ Function.Injective (c σ) ∧
        ∀ x y, (c σ x y : F) = z σ ^ (dotProduct x.toAdd y.toAdd).val) ∧
      ∀ (g : F ≃ₐ[L] F) (σ : F →ₐ[ℚ] ℂ), (∀ a, σ a = τ (g a)) →
        (∀ t, changeRoot σ t = changeRoot τ (chosenRootAction root g t)) ∧
        g (z σ) = ζ ∧ (∀ x y, g (c σ x y : F) = (χ x y : F)) ∧
        ∀ x y, σ (χ x y : F) =
          Complex.exp ((↑(changeRoot σ ((changeRoot τ).symm 1)).val : ℂ) *
            (2 * Real.pi * Complex.I / (N:ℂ))) ^ (dotProduct x.toAdd y.toAdd).val := by
  obtain ⟨z,c,h⟩ := singlePaidNormalized31 d root
  have base : z τ = ζ := τ.injective ((h τ).1.trans hζ.symm)
  refine ⟨z,c,base,?_,h,?_⟩
  · funext x
    apply MonoidHom.ext
    intro y
    apply Units.ext
    rw [(h τ).2.2.2, base, hv]
  · intro g σ hσ
    obtain ⟨act,_,eval⟩ := singlePaidRoots30 τ root ζ χ changeRoot hv hz hr g σ hσ
    have eq : g (z σ) = ζ := by
      exact τ.injective ((hσ (z σ)).symm.trans ((h σ).1.trans hζ.symm))
    refine ⟨act,eq,?_,eval⟩
    intro x y
    rw [(h σ).2.2.2, map_pow, eq, hv]

#print axioms singlePaidRootFamily32
end Q484.CompareFull.Split
