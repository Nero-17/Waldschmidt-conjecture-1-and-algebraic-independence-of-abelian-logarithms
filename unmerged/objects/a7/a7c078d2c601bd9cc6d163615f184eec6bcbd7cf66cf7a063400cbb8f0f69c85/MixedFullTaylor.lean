import Q484.Readout.NodeField

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology
namespace Q484.ChartPhysical
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.PositiveSection MvPolynomial

variable {K F : Type} [Field K] [Algebra K ℂ] [Field F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {σ : Type} [Fintype σ] {n dim : ℕ}
    {T : Type}
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (e : Fin dim ≃ Fin n ⊕ T)
local notation "Σ₀" => Unit ⊕ (Option (Fin dim) × σ)

def mixedFullTaylor (ψ : F →+* ℂ) (q : MvPolynomial Σ₀ F)
    (P : (Fin dim → ℕ) → MvPolynomial Σ₀ F) : Prop :=
  ∀ (s : ℂ) (Y : Option (Fin dim) → fieldRows E.total ℂ),
    (∀ a, (Y a).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U) →
    ∀ᶠ w in 𝓝 (0 : Fin dim → ℂ),
      let Z := fun v : Fin dim → ℂ => Sum.elim (fun _ : Unit => s)
        (fun ji : Option (Fin dim) × σ => sectionAt C (C.coord ji.2)
          (Y ji.1 + exp (t.symm (if ji.1 = none then (fun r => v (e.symm (.inl r))) else 0))))
      HasSum (fun a => eval (Z 0) (MvPolynomial.map ψ (P a)) * ∏ i, w i ^ a i)
        (eval (Z w) (MvPolynomial.map ψ q))

noncomputable def mixedFullField (P : Fin n → σ → MvPolynomial σ K)
    (i : Fin dim) : Σ₀ → MvPolynomial Σ₀ F
  | .inl _ => 0
  | .inr (none,j) => Sum.elim
      (fun r => rename (fun k => Sum.inr (none,k)) (MvPolynomial.map (algebraMap K F) (P r j)))
      (fun _ => 0) (e i)
  | .inr (some _,_) => 0

end Q484.ChartPhysical
