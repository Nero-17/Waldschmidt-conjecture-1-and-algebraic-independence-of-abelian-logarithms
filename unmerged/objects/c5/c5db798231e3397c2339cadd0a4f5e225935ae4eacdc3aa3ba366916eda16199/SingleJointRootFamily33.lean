import Q484.SignedFull.SinglePaidRootFamily32
import Q484.SignedFull.SingleJointCharacter32

namespace Q484.CompareFull.Split
open Q484.Height Q484.Main Q484.HeightGrid Q484.Readout Q484.Crystal

theorem singleJointRootFamily33 {A B : Type} [Fintype A] [Fintype B]
    {F : Set (A → ℤ)} {G : Set (B → ℤ)} {P : Finset ℕ} {q m : ℕ}
    (hf : m = sampledIndex F P q) (hg : m = sampledIndex G P q)
    (k d : ℕ) {K L : Type} [Field K] [NumberField K] [Field L] [Algebra L K]
    [NeZero (sampledIndex F P q ^ k)] (τ : K →ₐ[ℚ] ℂ) :
    let n := sampledIndex F P q ^ k
    let n' := sampledIndex G P q ^ k
    let h : n = n' := congrArg (fun i : ℕ => i ^ k) (hf.symm.trans hg)
    let Y := Multiplicative (Fin d → ZMod n)
    let Y' := Multiplicative (Fin d → ZMod n')
    let move := fun x : Y => Multiplicative.ofAdd (singleZModCast30 h ∘ x.toAdd)
    ∀ (root : ZMod n ≃+ killedBy n (Additive Kˣ))
      (ζ : K) (χ : Y → Y →* Kˣ) (changeRoot : (K →ₐ[ℚ] ℂ) → (ZMod n ≃+ ZMod n)),
      τ ζ = ZMod.stdAddChar (1 : ZMod n) →
      (∀ x y, (χ x y : K) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ((root ((changeRoot τ).symm 1)).val.toMul : K) = ζ →
      (∀ (σ : K →ₐ[ℚ] ℂ) t, σ ((root t).val.toMul : K) =
        Complex.exp ((↑(changeRoot σ t).val : ℂ) * (2 * Real.pi * Complex.I / (n:ℂ)))) →
      ∃ (z : (K →ₐ[ℚ] ℂ) → K) (c : (K →ₐ[ℚ] ℂ) → Y → Y →* Kˣ)
        (c' : (K →ₐ[ℚ] ℂ) → Y' → Y' →* Kˣ),
        z τ = ζ ∧ c τ = χ ∧ (∀ x y, c' τ (move x) (move y) = χ x y) ∧
        (∀ σ : K →ₐ[ℚ] ℂ, σ (z σ) = ZMod.stdAddChar (1 : ZMod n) ∧
          z σ ^ n' = 1 ∧ Function.Injective (c' σ) ∧
          (∀ x y, (c' σ x y : K) = z σ ^ (dotProduct x.toAdd y.toAdd).val) ∧
          ∀ x y, c' σ (move x) (move y) = c σ x y) ∧
        ∀ (g : K ≃ₐ[L] K) (σ : K →ₐ[ℚ] ℂ), (∀ a, σ a = τ (g a)) →
          g (z σ) = ζ ∧ ∀ x y, g (c' σ (move x) (move y) : K) = (χ x y : K) := by
  intro n n' h Y Y' move root ζ χ changeRoot hζ hv hz hr
  obtain ⟨z,c,hzτ,hcτ,all,act⟩ := singlePaidRootFamily32 (L:=L) τ root ζ χ changeRoot hζ hv hz hr
  have transfer (σ : K →ₐ[ℚ] ℂ) :
      ∃ ψ : Y' → Y' →* Kˣ, z σ ^ n' = 1 ∧ Function.Injective ψ ∧
        (∀ x y, (ψ x y : K) = z σ ^ (dotProduct x.toAdd y.toAdd).val) ∧
        ∀ x y, ψ (move x) (move y) = c σ x y := by
    obtain ⟨_,hpow,hinj,hval⟩ := all σ
    obtain ⟨hp,ψ,_,hi,he,hm,_⟩ :=
      singleJointCharacter32 (d:=d) hf hg k (z σ) hpow (c σ) hinj hval 1
    exact ⟨ψ,hp,hi,he,hm⟩
  choose c' hc using transfer
  refine ⟨z,c,c',hzτ,hcτ,?_,fun σ => ⟨(all σ).1,hc σ⟩,?_⟩
  · intro x y
    exact ((hc τ).2.2.2 x y).trans (by rw [hcτ])
  · intro g σ hσ
    refine ⟨(act g σ hσ).2.1,?_⟩
    intro x y
    rw [(hc σ).2.2.2]
    exact (act g σ hσ).2.2.1 x y

#print axioms singleJointRootFamily33
end Q484.CompareFull.Split
