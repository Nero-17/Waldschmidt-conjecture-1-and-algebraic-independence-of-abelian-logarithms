import Q484.MixedFull.MixedGaloisWave
import Q484.MixedFull.MixedAnalyticRow
namespace Q484.Mixed
open Q484.Main Q484.Readout Q484.Geometry CategoryTheory Q484.General
open Q484.Smooth Q484.QuantTheta Q484.FourierCut Filter Topology
open scoped Matrix CategoryTheory.MonObj Classical Fin.CommRing
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {U T : Type} [Fintype U] [DecidableEq U] [DecidableEq T] [Fintype T] {d N : ℕ} [NeZero N]
variable {K L F : Type} [Field F] [Field K] [Field L] [Algebra K L] [Algebra K F]
    [Algebra F L] [IsScalarTower K F L] {A : AbelianVariety K} (E : VectorExtension A)
    {C : Type*} [AddCommGroup C]
    (expE : (U → ℂ) →+ C)
    (kE : schemePoints E.total (Over.mk (fieldSpecMap K L)) →+ C)
    (σ : L →+* ℂ) (label : (U ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T kE σ (vectorTower E T F L (label w)) =
      periodValue (complexProductExp expE) N w)


local notation "Y" => FullGrid (U ⊕ T) N
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "ω" => (2*Real.pi*Complex.I : ℂ)

include hlab in
theorem mixedGaloisAnalytic (hi : Function.Injective label)
    (ho : ∀ z, N • z = 0 → ∃ v, label v = z)
    (g : F ≃ₐ[K] F) (τ : F →+* ℂ) (hτ : ∀ x, τ x = σ (algebraMap F L (g x)))
    (ιe : Fin d ≃ Letter (U ⊕ T)) :
    ∃ p : Equiv.Perm (U ⊕ T → ZMod N),
      (∀ v, label (p v) = vectorAct E T g (label v)) ∧
      ∀ b : U ⊕ T → ZMod N, ∃ h : (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
      ∀ (J m ℓ R : ℕ) (x : U ⊕ T → F) (Ψ : Matrix U U ℂ)
        (P : Y → (Fin d → ℕ) → MvPolynomial (U ⊕ T) F)
        (a : T → ℤ) (order : ℕ) (ε W : ℝ)
        (V : Matrix (Fin d) (Fin d) ℂ) (chart cut : Finset Y)
        (Ω : Set (Fin d → ℝ)) (eta : ℝ) (H bits : ℕ) (f : (Fin d → ℂ) → ℂ),
    let perm := torusCenterPerm p
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix (fun i => τ (x i))).submatrix ιe ιe)ᵀ
    let flat := fun y : Y => fullGridEquiv _ N y ∘ ιe
    let c := fun y : Y => fun j => (Q484.FourierCut.gridPoint (flat (perm y)) j : ℂ)
    V * M = 1 →
    chart.card * R^40 ≤ Fintype.card Y → cut.card * R^40 ≤ Fintype.card Y →
    retainedJets Ω eta ℓ H bits J (symbolDirections M)
      (f * markedTorusSymbol (markLinear ιe) (torusGridLinear ιe a)
        (∑ r, (a r : ℂ) * τ (x (.inr r))) order) →
    (Fintype.card (JetIndex d J × G):ℝ)*(1/2:ℝ)^bits ≤ ε →
    (2*(m:ℝ)^2+1)^d * 2^H ≤ W →
    (∀ y ∉ cut, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flat y)) Ωᶜ) →
    (∀ y ∉ chart, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flat (perm y))) Ωᶜ →
      AnalyticAt ℂ f (c y) ∧
      (∀ᶠ z in 𝓝 (0 : Fin d → ℂ), HasSum (fun k => τ (MvPolynomial.eval x (P y k)) * ∏ i, z i ^ k i)
        (f (c y + ∑ i, z i • symbolDirections M i)))) →
    AnalyticRow J m ℓ R τ x h M (mixedOrder ιe N) (markAddEquiv b).toEquiv P
      (fun y => y.1.val) (fun y => (label y.2.1).2.toMul) a (ιe.symm (.inl ()))
      (fun i => (gridWeight ιe a i : F)) order ε W := by
  obtain ⟨p,hp,hζ,hm⟩ := mixedGaloisWave E expE kE σ label hlab hi ho g τ hτ ιe
  refine ⟨p,hp,fun b => ?_⟩
  obtain ⟨h,hh⟩ := hm b
  refine ⟨h,?_⟩
  intro J m ℓ R x Ψ P a order ε W V chart cut Ω eta H bits f perm M flat c hV
  exact mixedAnalyticRow J m ℓ R τ x h Ψ (mixedOrder ιe N) (markAddEquiv b).toEquiv
    perm ιe P (fun y => (label y.2.1).2.toMul) a order ε W V chart cut Ω eta H bits f
    hV hh (fun _ => rfl) (hζ a)
#print axioms mixedGaloisAnalytic
end
end Q484.Mixed
