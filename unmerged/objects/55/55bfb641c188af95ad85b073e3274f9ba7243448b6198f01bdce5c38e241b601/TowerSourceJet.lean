import Q484.QuantFull.SourceDivision
import Q484.QuantFull.RawOrbitOfSource
import Q484.Quant.Galois
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.General 
open Q484.Readout Q484.ReceivingFull
open Q484.Geometry Q484.Arch Q484.TangentBase
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} (hexp : complexExponential E exp)
    {n : ℕ} (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (hD : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (D i s) y.toMul.left hy)

open Q484.Local
set_option maxHeartbeats 2400000

open MvPolynomial
variable {dim l : ℕ} {T : Type} (e : Fin dim ≃ Fin n ⊕ T)
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (s : ℂ) (z : Fin n ⊕ T → ℂ)
local notation "i₀" => (h.symm (Sum.inl ()))

open Q484.FourierCut
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
local notation "Σ₀" => Unit ⊕ (Option (Fin dim) × ρ)


open Q484.Mixed Q484.Division Q484.Spread Q484.Main Q484.Smooth
open scoped Matrix
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
variable {F Ω : Type} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
     [Fintype T] [DecidableEq T] {N : ℕ} [NeZero N]
local notation "Y" => FullGrid (Fin n ⊕ T) N
local notation "G" => Multiplicative (Fin l → ZMod N)
include hexp hD in
theorem towerSourceJet [NumberField K] [NumberField F] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (σ₀ : F →ₐ[ℚ] ℂ) (hσ₀ : ∀ x, σ₀ x = algebraMap L ℂ (algebraMap F L x)) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total)
      (algebraMap L ℂ) (vectorTower E T F L (label w)) =
      periodValue (complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)) N w)
    (Q : vectorPoints E T F) (U : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
    (w : T → ℂ)
    (hdiv : vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T F L Q) = complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)
        ((N : ℂ)⁻¹ • Sum.elim (basis.symm U) (complexTorusFrame.symm w)))
    (q : MvPolynomial Σ₀ F) (a : T → ℤ)
    (S : Set (Fin l → ℝ)) (eta rad bound : ℝ)
    (heta : 0 < eta) (hr : 0 ≤ rad) (hbound : 1 ≤ bound)
    (balls : generatorBalls (mixedSourceGenerators (E := E) e ιe exp basis U C) S eta rad bound)
    (y : Y) (hy : mixedKeep C (fun j : Option (Fin dim) => (gridBlock Q label y (j.map e)).1))
    (hdist : 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (mixedFlat ιe N y)) Sᶜ)
    (k : Fin l → ℕ) :
    let z₀ := Sum.elim (t U) w
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z₀).submatrix ιe ιe)ᵀ
    let f := conjugatePolynomial σ₀.toRingHom q (mixedSourceGenerators (E := E) e ιe exp basis U C)
    let χ := fun x => Complex.exp (sourceTorusLinear ιe a z₀ x)
    let b := fun y : Y => letterCoeff q (mixedCoordinates e (mixedDirectionIndex e ιe)
      C D ((y.1.val : F) / N) (fun j => (gridBlock Q label y (j.map e)).1))
    let u := fun y : Y => torusJet (gridTorus label Q y) a (fun i => (gridWeight ιe a i : F))
    σ₀ (Q484.Mixed.jetConvolution (b y) (u y) k) =
      holoMultiDeriv (symbolDirections M) k (f * χ)
        (fun i => (Q484.FourierCut.gridPoint (mixedFlat ιe N y) i : ℂ)) /
          ∏ i, ((k i).factorial : ℂ) := by
  letI := vectorAction E T F
  let σ := IsScalarTower.toAlgHom K L ℂ
  let τ := σ.comp (IsScalarTower.toAlgHom K F L)
  have ht : τ.toRingHom = σ₀.toRingHom := by
    ext x
    exact (hσ₀ x).symm
  obtain ⟨hQ, hQT⟩ := sourceDivision (N := N) exp basis σ Q U w hdiv
  intro z₀ Ψ M f χ b u
  let c := Q484.FourierCut.gridPoint (mixedFlat ιe N y)
  let p := fun i => (c i : ℂ)
  have hτ : ∀ x, τ x = σ (algebraMap F L ((1 : F ≃ₐ[K] F) x)) := fun _ => rfl
  have hc := mixedSourceCenter e ιe exp basis σ label hlab Q U hQ hi ho hf 1 τ hτ y
  rw [map_one] at hc
  obtain ⟨hs,hp⟩ := hc
  obtain ⟨ha,hsum⟩ := mixedSourceGood C hexp t D hD e ιe basis U Q label y hy τ q
    z₀ (fun _ => rfl) c hs hp heta hr hbound balls hdist
  have hphase := sourceTorusValue E (exp.comp basis.toLinearMap.toAddMonoidHom)
    (restrictPoints E.total (embeddingArrow σ)) σ.toRingHom label hlab ιe a z₀ Q hQT
    hi ho hf 1 τ.toRingHom hτ y
  rw [map_one] at hphase
  have hχ : AnalyticAt ℂ χ p := ((sourceTorusLinear ιe a z₀).analyticAt p).cexp
  unfold f
  rw [← ht, hσ₀]
  symm
  refine (div_eq_iff (Finset.prod_ne_zero_iff.mpr (fun i _ => ?_))).mpr ?_
  · exact_mod_cast (Nat.factorial_pos (k i)).ne'
  refine holoMultiDeriv_eq_coeff (fun i => τ (Q484.Mixed.jetConvolution (b y) (u y) i))
    (symbolDirections M) p (ha.mul hχ) ?_ k
  filter_upwards [hsum] with w hw
  exact Q484.Mixed.jetConvolution_hasSum τ.toRingHom (b y) (u y) w hw
    (sourceTorusSeries τ.toRingHom (gridTorus label Q y) ιe a z₀ (symbolDirections M) p
      (sourceTorusDirections ιe a Ψ z₀) hphase w)

#print axioms towerSourceJet
end
end Q484.QuantTheta
