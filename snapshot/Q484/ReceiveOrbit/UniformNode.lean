import Q484.ReceiveOrbit.UniformReceiveRows
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

open Q484.General
theorem receiveRowsAt.node {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
    [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n dim l : ℕ} {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (k power d : ℕ) (α T' cGrid Cmin : ℝ) (b m aux : ℕ)
    (rows : receiveRowsAt (L:=L) E C e exp t bix ιe D k power d α T' cGrid Cmin b m aux) :
    let R := smoothR m
    let N := m ^ power
    let J := jetOrder m
    let prec := precision α m aux
    let sz := ⌊prec * R^cGrid⌋₊+1
    let ℓ := ⌈prec * R ^ (receiveExponent d k b T')⌉₊
    let order := ⌈42 * prec⌉₊
    let C₀ := max Cmin (receiveExponent d k b T' + 45)
    let ε := (2:ℝ)^(-(prec * R^T'))
    let W := (2:ℝ)^(prec * R^C₀)
    ∀ [NeZero N],
    ∀ {F β V : Type} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L] [Normal K F]
      (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
      (hlab : ∀ a, vectorEmbedding E T (towerPoints K L ℂ E.total)
        (algebraMap L ℂ) (vectorTower E T F L (label a)) =
        periodValue (complexProductExp (exp.comp e.toLinearMap.toAddMonoidHom)) N a)
      (hinj : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ a, label a = y)
      (q : BoundedFrequency l m → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
      (hdeg : ∀ u, ((q u).totalDegree:ℝ) ≤ (m:ℝ)*R^(d+3))
      (hsize : ∀ u (τ : F →+* ℂ), Real.log (1 + ∑ a ∈ (q u).support, ‖τ ((q u).coeff a)‖) ≤ (m:ℝ)*R^(d+3)),
    let Ψ := LinearMap.toMatrix' (e.trans t).symm.toLinearMap
    let χ := fun u => sourceTorusFreq ιe u
    ∀ (places : Finset V) (shift : V → Fin n ⊕ T → ZMod N), ∀ v ∈ places, ∀ (i : (Fin n ⊕ T) → Fin sz) (φ : F →ₐ[K] ℂ),
    let x := fun a => ((i a).val : ℤ)
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix (fun a => (x a : ℂ))).submatrix ιe ιe)ᵀ
    ∃ h : (Matrix (Fin l) (Fin l) (ZMod N))ˣ, ∀ (_ : Fin k × β) (u : BoundedFrequency l m),
      AnalyticRow J m ℓ ⌊R⌋₊ φ.toRingHom (fun i => (x i : F)) h M (mixedOrder ιe N)
        (markAddEquiv (shift v)).toEquiv
        (fun y => Q484.Mixed.jetConvolution
          (fun j => mixedGridPolynomial bix (mixedDirectionIndex bix ιe) C D label y order
            (max J (∑ i, j i)) (q u) j)
          (fun j => MvPolynomial.C (torusJet (pureColumnValue bix label y) (pureColumnFreq bix ιe u)
            (fun i => (pureColumnWeight bix ιe u i : F)) j)))
        (fun y => y.1.val) (fun y => (label y.2.1).2.toMul)
        (χ u) (ιe.symm (.inl ())) (fun i => (gridWeight ιe (χ u) i : F)) order ε W
 := by
  intro R N J prec sz ℓ order C₀ ε W nz F β V _ _ _ _ _ label hlab hinj ho q hdeg hsize Ψ χ places shift v _ i φ
  unfold receiveRowsAt at rows
  obtain ⟨_,_,_,_,_,_,_,run⟩ := rows
  obtain ⟨g,hg⟩ := @run nz F (BoundedFrequency l m) _ _ _ _ _ label hlab hinj ho q id hdeg hsize (shift v) i φ
  exact ⟨g,fun _ u => hg u⟩
#print axioms receiveRowsAt.node
end Q484.QuantTheta
