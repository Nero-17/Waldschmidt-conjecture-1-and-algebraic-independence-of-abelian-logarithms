import Q484.ChartPhysical.AppliedGrid
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.ChartPhysical
open Q484.FourierCut Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

open Q484.Smooth Q484.Local Q484.PositiveSection MvPolynomial
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000
open Q484.Stopping
open NumberField
set_option synthInstance.maxSize 8192
variable {n : ℕ} {σ : Type} [Fintype σ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    {F : Type} [Field F] [NumberField F] [Algebra K F] {Letters Places₀ : Type}
    (m D power : ℕ) (α : ℝ) (d₀ k : ℕ) (paper : Bool) [NeZero (m^power)]
    (label : (Fin n → ZMod (m^power)) →+ fieldRows E.total F)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (c c₀ : ℕ) (S : ℝ)
local notation "dim₀" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "reg" => JetIndex dim₀ (sectionOrder paper m k) × Multiplicative (FullGrid (Fin n) (m^power))

def DiscBoxes (π : Places₀ → Equiv.Perm reg) (shift : Places₀ → Letters → Matrix reg reg (MvPolynomial (Fin n) F)) : Prop :=
    ∀ (ψ : F →ₐ[K] ℂ), Function.Injective label →
    ∀ (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (a₀ d : ℕ) (B : ℝ) (e₁ e₂ b : ℕ) (T : ℝ),
    AppliedGrid exp e t C m D power α d₀ k a₀ d B e₁ e₂ b T paper →
          (∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
            ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
              sectionValue C.U (Δ i s) y.toMul.left hy) →
          ∀ (P : Fin n → σ → MvPolynomial σ K),
          (letI := (sectionConstants C).toAlgebra
           ∀ i j, aeval C.coord (P i j) = Δ i (C.coord j)) →
          (∀ i j, simplexMass (MvPolynomial.map ψ.toRingHom (nodeField P i j)) ≤ B) →
          (∀ i j, (nodeField (F := F) P i j).totalDegree ≤ d) →
      let l := Fintype.card (Fin 1 × Letter (Fin n))
      let R := smoothR m
      let N := m ^ power
      let prec :=  precision α m D

      let s := ((d₀+6:ℕ):ℝ) + 1
      let bits := ⌈prec * R ^ (s + T + (k : ℝ) + 70)⌉₊
      let L := ⌈prec * R ^ (s + T + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      0 < L ∧ 0 < ⌊R⌋₊ ∧ L * ⌊R⌋₊ ^ 40 ≤ N ∧ L ≤ m ^ 2 ∧
          ∃ p : ((Fin n → ZMod N) ≃ₗ[ℤ] (Fin n → ZMod N)),
          (∀ v, archPoints E ψ (label v) =
            periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N (p v)) ∧
          ∀ z : Fin n → ℤ, (∀ i, |(z i : ℝ)| ≤ (m:ℝ)^a₀) →
          let u := fun i => (z i : F)
          let y := fun i => (z i : ℂ)
          let mat := shiftBasisMatrix (flattenShift n) e t (t.symm y)
          let v := symbolDirections mat
          ψ.toRingHom ∘ u = y ∧ mat⁻¹ * mat = 1 ∧
          (∀ i j, ‖mat i j‖ ≤ (m:ℝ)^e₂) ∧ (∀ i j, ‖mat⁻¹ i j‖ ≤ (m:ℝ)^e₂) ∧
          (∀ i, (∑ r, ‖v i r‖) * (2 * Real.pi) ≤ (m : ℝ)^e₁) ∧
          let J := sectionOrder paper m k
          let G := Multiplicative (FullGrid (Fin n) N)
          let point := fun g : G => Q484.FourierCut.gridPoint (flattenOne n N (nodeCenterPerm p.toEquiv g.toAdd))
          let V : Matrix (JetIndex l J × G) (JetIndex l J × (Fin l → Fin N)) ℂ := signedColumns J point v (frequency (N := N) (fun i : JetIndex l J => i.val))
          let W := frameLog l N J (max 1 ((m:ℝ)^e₂))
          ∃ U : Matrix (JetIndex l J × (Fin l → Fin N)) (JetIndex l J × G) ℂ,
          U * V = 1 ∧ V * U = 1 ∧
          (∀ i j, ‖U i j‖ ≤ Real.exp (3*J*W)) ∧ (∀ i j, ‖V i j‖ ≤ Real.exp (J*W)) ∧
          let X := JetIndex l J × G
          let I := JetIndex l J × (Fin l → Fin N)
          ∀ (w : Places₀) (r : Letters),
            let P := prec
            let u := Real.exp (3*J*W)
            let v := Real.exp (J*W)
            let B := (m:ℝ)^a₀
            let W := (2:ℝ)^(prec*R^((d₀+8:ℕ):ℝ))
    let A := (((shift w r).submatrix (π w).symm (π w).symm).map (eval (fun i => (z i : F)))).map ψ.toRingHom
    let size := (Fintype.card X:ℝ)
    let norm := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I)
    ∃ (E : Matrix X X ℂ) (D M : Matrix I I ℂ),
      U * (A-E) * V = D + M ∧
      (∀ x y, frequencyBox L ⌊R⌋₊ x ≠ frequencyBox L ⌊R⌋₊ y → D x y = 0) ∧
      M.rank * ⌊R⌋₊^31 ≤ (2*l+4*c+c₀+2)*Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) E‖ ≤ (2:ℝ)^(-P*R^T) ∧
      ‖norm D‖ ≤ W ∧
      ‖norm M‖ ≤ size * (size^2 * (u * ((S+1)^n * Real.exp S * B^S + (1/2:ℝ)^bits) * v)) + W

end Q484.ChartPhysical
