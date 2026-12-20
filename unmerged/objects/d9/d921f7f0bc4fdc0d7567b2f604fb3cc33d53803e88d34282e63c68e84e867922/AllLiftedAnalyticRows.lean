import Q484.OneEquation.JetGeometry
import Q484.QuantFull.AllAnalyticRows
namespace Q484.QuantTheta
open Q484.OneEquation Q484.Stopping
open Q484.Mixed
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

variable [Algebra K ℂ] [Normal K F] {Ω : Type}

include hlab in
theorem allLiftedAnalyticRows [NumberField K] (hbase : ∀ a : K, σ (algebraMap K L a) = algebraMap K ℂ a)
    (hi : Function.Injective label) (ho : ∀ z, N • z = 0 → ∃ v, label v = z)
    (ιe : Fin d ≃ Letter (U ⊕ T)) (Ψ : Matrix U U ℂ) (hΨ : IsUnit Ψ.det)
    (J m ℓ R order : ℕ) (ε W : ℝ)
    (P : Ω → Y → (Fin d → ℕ) → MvPolynomial (U ⊕ T) F)
    (χ : Ω → T → ℤ)
    (b : U ⊕ T → ZMod N) (x : U ⊕ T → ℤ) (φ : F →ₐ[K] ℂ)
    (rows : ∀ (aut₀ : F ≃ₐ[K] F),
      (∀ a, φ a = σ (algebraMap F L (aut₀ a))) →
      ∀ p : Equiv.Perm (U ⊕ T → ZMod N),
      (∀ a, label (p a) = vectorAct E T aut₀ (label a)) →
      ∀ (u : Ω),
      let perm := torusCenterPerm p
      let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix (fun i => (x i : ℂ))).submatrix ιe ιe)ᵀ
      let flat := fun y : Y => fullGridEquiv _ N y ∘ ιe
      let c := fun y : Y => fun j => (Q484.FourierCut.gridPoint (flat (perm y)) j : ℂ)
      ∃ (chart cut : Finset Y) (S : Set (Fin d → ℝ)) (eta : ℝ) (H bits : ℕ) (f : (Fin d → ℂ) → ℂ),
      chart.card * R^40 ≤ Fintype.card Y ∧ cut.card * R^40 ≤ Fintype.card Y ∧
      retainedJets S eta ℓ H bits J (symbolDirections M)
        (f * markedTorusSymbol (markLinear ιe) (torusGridLinear ιe (χ u))
          (∑ r, (χ u r : ℂ) * (x (.inr r) : ℂ)) order) ∧
      (Fintype.card (JetIndex d J × G):ℝ)*(1/2:ℝ)^bits ≤ ε ∧
      (2*(m:ℝ)^2+1)^d * 2^H ≤ W ∧
      (∀ y ∉ cut, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flat y)) Sᶜ) ∧
      (∀ y ∉ chart, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flat (perm y))) Sᶜ →
        AnalyticAt ℂ f (c y) ∧
        (∀ᶠ z in 𝓝 (0 : Fin d → ℂ), HasSum (fun k =>
          φ (MvPolynomial.eval (fun i => (x i : F)) (P u y k)) * ∏ i, z i ^ k i)
          (f (c y + ∑ i, z i • symbolDirections M i)))))
    :
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹)).submatrix ιe ιe *
      (liftedJet K ιe).map (MvPolynomial.eval₂Hom (algebraMap K ℂ) (fun i => (x i : ℂ))))ᵀ
    ∃ h : (Matrix (Fin d) (Fin d) (ZMod N))ˣ, ∀ u : Ω,
      AnalyticRow J m ℓ R φ.toRingHom (fun i => (x i : F)) h M (mixedOrder ιe N)
        (markAddEquiv b).toEquiv (P u) (fun y => y.1.val) (fun y => (label y.2.1).2.toMul)
        (χ u) (ιe.symm (.inl ())) (fun i => (gridWeight ιe (χ u) i : F)) order ε W := by
  intro M
  have he : (liftedJet K ιe).map (MvPolynomial.eval₂Hom (algebraMap K ℂ) (fun i => (x i : ℂ))) =
      (jetMatrix (fun i => (x i : ℂ))).submatrix ιe ιe := by
    rw [← jetFin_eval ιe (algebraMap ℚ ℂ)]
    ext i j
    exact eval₂_lift_rat K _ _
  unfold M
  rw [he, Matrix.submatrix_mul_equiv]
  exact allAnalyticRows E expE kE σ label hlab hbase hi ho ιe Ψ hΨ J m ℓ R order ε W P χ b x φ rows

#print axioms allLiftedAnalyticRows
end
end Q484.QuantTheta

